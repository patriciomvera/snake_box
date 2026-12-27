import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s23188 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17047249022) (lf 90117) (lf 90117)) (node (lf 134702591025301) (lf 1144009971320061998) (lf 134702591025301) (lf 134702591025301)) (node (lf 6376054815) (lf 1130522264732368932) (lf 6376054815) (lf 6376054815)) (lf 3449251)) (node (node (lf 14161191059) (lf 963875883843240000) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 1135012667535720512) (lf 1466523) (lf 1466523)) (node (lf 6912794663) (lf 891820488761327684) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 1400995) (lf 100066161770526) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1144031961552781398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007157) (lf 107756703318024) (lf 2007157) (lf 2007157)) (lf 10940022880)) (node (node (lf 11611234443) (lf 963862685677174824) (lf 11611234443) (lf 11611234443)) (node (lf 119311441649815) (lf 138004547862540) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956299961) (lf 140749837729828) (lf 141303956299961) (lf 141303956299961)) (lf 864791194952532022))) (node (node (node (lf 1597587) (lf 1134993977985957918) (lf 1597587) (lf 1597587)) (node (lf 93696104730988573316399126) (lf 864790089333997620) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843811) (lf 891803996086911014) (lf 843811) (lf 843811)) (lf 3408159)) (node (node (lf 3691241495) (lf 139648446742604) (lf 3691241495) (lf 3691241495)) (node (lf 16980123837) (lf 117660629778496) (lf 16980123837) (lf 16980123837)) (node (lf 108807751456828358694338600) (lf 1044943975603830854) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178857)) (node (node (lf 8412490009117514285188) (lf 1134993975838081054) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 85222083428360) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135043461982863540) (lf 1098987168514752520) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 878307491057238046)) (node (node (lf 129754989961386) (lf 810742496564248620) (lf 129754989961386) (lf 129754989961386)) (node (lf 66526963769431) (lf 129752774836238) (lf 66526963769431) (lf 66526963769431)) (node (lf 1024123) (lf 118759604551728) (lf 1024123) (lf 1024123)) (lf 12886237248))) (node (node (node (lf 1105927) (lf 11544002604) (lf 1105927) (lf 1105927)) (node (lf 106115288719541) (lf 1116991671688233012) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990819) (lf 138001863180336) (lf 1990819) (lf 1990819)) (lf 3178801)) (node (node (lf 963870386419851398) (lf 1144050655263965304) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8523341871) (lf 1117010363385823304) (lf 8523341871) (lf 8523341871)) (node (lf 9224444023324234301610) (lf 1130538760896692312) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277175)) (node (node (lf 127005875364007) (lf 139648580960286) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 138003205521416) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905775538359) (lf 17181376526) (lf 136905775538359) (lf 136905775538359)) (lf 783718697226534947)) (node (node (lf 130854635823274) (lf 1135001672419475500) (lf 130854635823274) (lf 130854635823274)) (node (lf 761931) (lf 1130522263658627092) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 1044953873154637912) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 139648916504648))) (node (node (node (lf 4899020805) (lf 963869286773473332) (lf 4899020805) (lf 4899020805)) (node (lf 1007677) (lf 1135007169977614390) (lf 1007677) (lf 1007677)) (node (lf 16443613413) (lf 107764488822852) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 14832607389) (lf 9150368773764572102686) (lf 14832607389) (lf 14832607389)) (node (lf 175926223011888) (lf 139646433230924) (lf 175926223011888) (lf 175926223011888)) (node (lf 17114718443) (lf 1099008061853302892) (lf 17114718443) (lf 17114718443)) (lf 3539327)) (node (node (lf 57727649128485) (lf 9371729708147047514152) (lf 57727649128485) (lf 57727649128485)) (node (lf 64327403610133) (lf 85222217662476) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 882787994900496406) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 819750800632234030)) (node (node (lf 12282388627) (lf 9371756733043346669614) (lf 12282388627) (lf 12282388627)) (node (lf 1663131) (lf 1044920335768289302) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 1153049061244076102) (lf 141304359002305) (lf 141304359002305)) (lf 138549404860500)))) (node (node (node (node (lf 1106053) (lf 756691609286148126) (lf 1106053) (lf 1106053)) (node (lf 9002857885867424759972) (lf 9298122879135705120814) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038111) (lf 1071946881670430756) (lf 14967038111) (lf 14967038111)) (lf 3211529)) (node (node (lf 5704687637) (lf 1135012669683630144) (lf 5704687637) (lf 5704687637)) (node (lf 2056347) (lf 105559559340096) (lf 2056347) (lf 2056347)) (node (lf 15638257831) (lf 1044942876092203076) (lf 15638257831) (lf 15638257831)) (lf 3375457)) (node (node (lf 88255274378863047984037892) (lf 864777995511398430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13222035588) (lf 9298276023513268551766) (lf 13222035588) (lf 13222035588)) (node (lf 68727329169461) (lf 107764488110088) (lf 68727329169461) (lf 68727329169461)) (lf 136350381867128)) (node (node (lf 8633859947400709554314) (lf 1116985074618466344) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076798002144061571270) (lf 17181138956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956283625) (lf 972868784883105830) (lf 141303956283625) (lf 141303956283625)) (lf 963877534855512118))) (node (node (node (lf 1409359877) (lf 810740302372831272) (lf 1409359877) (lf 1409359877)) (node (lf 135802102669479) (lf 9298023803242437673012) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 47830836371475) (lf 136349911810132) (lf 47830836371475) (lf 47830836371475)) (node (lf 12684992669) (lf 1116998268757999680) (lf 12684992669) (lf 12684992669)) (node (lf 136904835899561) (lf 1071965573368102982) (lf 136904835899561) (lf 136904835899561)) (lf 3342697)) (node (node (lf 30239724216359) (lf 1116979577060229150) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 90170355646472) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023543) (lf 140753058463752) (lf 2023543) (lf 2023543)) (lf 89620801552414)) (node (node (lf 26941189316623) (lf 819749695282135084) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769429) (lf 17181925390) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056435) (lf 17181376560) (lf 2056435) (lf 2056435)) (lf 1135014321366990912))) (node (node (node (lf 4764803079) (lf 819750800162471982) (lf 4764803079) (lf 4764803079)) (node (lf 136902151184567) (lf 139650057355316) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 138003205521456) (lf 7852597349) (lf 7852597349)) (lf 3424565)) (node (node (lf 5972877321) (lf 92369580261406) (lf 5972877321) (lf 5972877321)) (node (lf 17114341567) (lf 1135043453861691464) (lf 17114341567) (lf 17114341567)) (node (lf 13429720636300764741676) (lf 1062977065811017832) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3187075)) (node (node (lf 8486322024707362447522) (lf 6420241649148895789096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663175) (lf 138004547862536) (lf 1663175) (lf 1663175)) (node (lf 136905775440087) (lf 140751984590862) (lf 136905775440087) (lf 136905775440087)) (lf 878297596391964716)) (node (node (lf 35737416622125) (lf 9150548925446248644652) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608356753915930) (lf 1071941933398343700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902398014) (lf 140753864425588) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 10939531340))) (node (node (node (lf 111062084173963) (lf 1144013271868620852) (lf 111062084173963) (lf 111062084173963)) (node (lf 417835) (lf 117659958689846) (lf 417835) (lf 417835)) (node (lf 16443547813) (lf 118759605100632) (lf 16443547813) (lf 16443547813)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 810734799177547806) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 1144050653250650188) (lf 565315) (lf 565315)) (node (lf 140203773452463) (lf 140754334629998) (lf 140203773452463) (lf 140203773452463)) (lf 95668451639342)) (node (node (lf 101716168335525) (lf 100066832859176) (lf 101716168335525) (lf 101716168335525)) (node (lf 102762974726248130400632852) (lf 137999849668620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528440393833) (lf 140749837615126) (lf 66528440393833) (lf 66528440393833)) (lf 95662343831587)) (node (node (lf 64324987412517) (lf 100067235512366) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321741) (lf 140754333909014) (lf 6510321741) (lf 6510321741)) (lf 1157564759124410560) (lf 117658683703382)))) (node (node (node (node (lf 1597573) (lf 819742004069449758) (lf 1597573) (lf 1597573)) (node (lf 9002857885867424645268) (lf 136351119769646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1585320401457348696) (lf 140748495478820) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301)) (node (node (lf 85771907383428) (lf 1278024) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575917) (lf 1144019866924712000) (lf 4362575917) (lf 4362575917)) (node (lf 16577781959) (lf 1071964473856475204) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 95119098552453) (lf 9298023791147809767454) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 138555109113976) (lf 1630279) (lf 1630279)) (node (lf 136905641320629) (lf 17181376520) (lf 136905641320629) (lf 136905641320629)) (lf 139651064234110)) (node (node (lf 59926672416781) (lf 6641611587432091074604) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061472918) (lf 10402267150) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641107641) (lf 140748628820006) (lf 136905641107641) (lf 136905641107641)) (lf 1135007172595253302))) (node (node (node (lf 4630618117) (lf 1144006674798854184) (lf 4630618117) (lf 4630618117)) (node (lf 135802505322663) (lf 98961684267060) (lf 135802505322663) (lf 135802505322663)) (node (lf 1925351) (lf 1098969578946330662) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 118209782145171) (lf 1117010365802020950) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 139650862661696) (lf 1564735) (lf 1564735)) (node (lf 1117020816129425576) (lf 1130538759688732742) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342703)) (node (node (lf 88859811120685952352403462) (lf 117658348077086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 16844718088) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528440148023) (lf 17181376524) (lf 66528440148023) (lf 66528440148023)) (lf 10940039198)) (node (node (lf 61026049810471) (lf 105564659515436) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510288969) (lf 1130494775867523092) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675216444) (lf 1044953867785797680) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 5637734467))) (node (node (node (lf 2617434119) (lf 95667981287470) (lf 2617434119) (lf 2617434119)) (node (lf 136901614280873) (lf 105565330604086) (lf 136901614280873) (lf 136901614280873)) (node (lf 7315693605) (lf 138004547862576) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 153937533648904) (lf 7895981169550786134046) (lf 153937533648904) (lf 153937533648904)) (node (lf 12819226783) (lf 136347495596108) (lf 12819226783) (lf 12819226783)) (node (lf 1135037413930598572) (lf 1099005862830047336) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3416479)) (node (node (lf 1384489) (lf 7895981175048344272936) (lf 1384489) (lf 1384489)) (node (lf 130856783528134) (lf 138005084798984) (lf 130856783528134) (lf 130856783528134)) (node (lf 140204310421687) (lf 140749837598740) (lf 140204310421687) (lf 140204310421687)) (lf 94568939356204)) (node (node (lf 1369121227842879528) (lf 139649520484396) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1810587) (lf 747682760361295894) (lf 1810587) (lf 1810587)) (node (lf 141304358887647) (lf 1153030369411907652) (lf 141304358887647) (lf 141304358887647)) (lf 139651063988300))) (node (node (node (lf 25840603750407) (lf 963870386285101110) (lf 25840603750407) (lf 25840603750407)) (node (lf 1548459) (lf 1116992771199860790) (lf 1548459) (lf 1548459)) (node (lf 7986815079) (lf 129754721378412) (lf 7986815079) (lf 7986815079)) (lf 3342663)) (node (node (lf 12953313437) (lf 98966650126366) (lf 12953313437) (lf 12953313437)) (node (lf 1614019) (lf 1117010363385823316) (lf 1614019) (lf 1614019)) (node (lf 1990771) (lf 82466593488904) (lf 1990771) (lf 1990771)) (lf 105564056289344)) (node (node (lf 101166412513444) (lf 92364614467624) (lf 101166412513444) (lf 101166412513444)) (node (lf 65426915254343) (lf 16845832204) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693419988264583256) (lf 1153051257046138902) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 11678277678)) (node (node (lf 11363716796102272647188) (lf 864786791604420654) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8389369933) (lf 137999715532836) (lf 8389369933) (lf 8389369933)) (lf 141304157634752) (lf 786499)))) (node (node (node (node (lf 1204363) (lf 963857192145567774) (lf 1204363) (lf 1204363)) (node (lf 11437512784544503578662) (lf 9372080992216517935150) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 193520556802136) (lf 101166211096614) (lf 193520556802136) (lf 193520556802136)) (lf 3260687)) (node (node (lf 1237015) (lf 10469769292) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 1116998268757901376) (lf 8389107757) (lf 8389107757)) (node (lf 66527500509225) (lf 140750642962500) (lf 66527500509225) (lf 66527500509225)) (lf 3195235)) (node (node (lf 125906229502117) (lf 963857187447865374) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 10401972232) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905641205941) (lf 1107993268392067080) (lf 136905641205941) (lf 136905641205941)) (lf 878300893987373086)) (node (node (lf 130304812884133) (lf 95669054717996) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106603593) (lf 138001863180302) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 8781623047872106397734) (lf 136904835801273) (lf 136904835801273)) (lf 107215269298240))) (node (node (node (lf 11074183301) (lf 864785696924631084) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925142) (lf 1135006070465986612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 140754334040102) (lf 1990891) (lf 1990891)) (lf 3457321)) (node (node (lf 118209782145159) (lf 139648446742624) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523358271) (lf 6443139144) (lf 8523358271) (lf 8523358271)) (node (lf 16040960235) (lf 1130531064315183192) (lf 16040960235) (lf 16040960235)) (lf 3228021)) (node (node (lf 100616656707719) (lf 10603986974) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101460469257547055112) (lf 138001863180296) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 113039213253971785714155574) (lf 972868784883023886) (lf 113039213253971785714155574) (lf 113039213253971785714155574)) (lf 1134996726899245086)) (node (node (lf 131403384971431) (lf 963864884029227052) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644776150) (lf 882790749048438804) (lf 16644776150) (lf 16644776150)) (node (lf 141304224653533) (lf 972885284000301124) (lf 141304224653533) (lf 141304224653533)) (lf 1335368))) (node (node (node (lf 13355901063) (lf 1116988375569465390) (lf 13355901063) (lf 13355901063)) (node (lf 1116998273120764072) (lf 100061195894838) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15906709733) (lf 135250333057072) (lf 15906709733) (lf 15906709733)) (lf 3440961)) (node (node (lf 1302683) (lf 6715398556030482104350) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702576) (lf 1117010363385823308) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1957999) (lf 140753058881640) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 26940786663433) (lf 783718698971414568) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 17181925384) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 7969732112650693017622) (lf 135805189939383) (lf 135805189939383)) (lf 13087637548)) (node (node (lf 7717953587) (lf 810743595539005486) (lf 7717953587) (lf 7717953587)) (node (lf 1728715) (lf 138001058545686) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 1153049061109858372) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 13087014996))) (node (node (node (lf 1204243) (lf 1135007172125491254) (lf 1204243) (lf 1204243)) (node (lf 1564843) (lf 139650191573046) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 138005085356148) (lf 7449927751) (lf 7449927751)) (lf 3424597)) (node (node (lf 303139) (lf 819741998432305182) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 136347495694420) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443662515) (lf 101166075904008) (lf 16443662515) (lf 16443662515)) (lf 10940022868)) (node (node (lf 127555698237606) (lf 1134999473396187176) (lf 127555698237606) (lf 127555698237606)) (node (lf 103367511432038939215151126) (lf 118757658394636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 101166076002340) (lf 136905775554793) (lf 136905775554793)) (lf 98966985932852)) (node (node (lf 134702322573477) (lf 95663149350958) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510338135) (lf 1130511269615927332) (lf 6510338135) (lf 6510338135)) (lf 3219847) (lf 139648916504672))))) (node (node (node (node (node (lf 286725) (lf 1135043456478969976) (lf 286725) (lf 286725)) (node (lf 103915996881045) (lf 11677630510) (lf 103915996881045) (lf 103915996881045)) (node (lf 8523603999) (lf 1044925283906158628) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 12013723795) (lf 105563586035776) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 1144019866924679232) (lf 2056371) (lf 2056371)) (node (lf 16040927463) (lf 1130512371275055172) (lf 16040927463) (lf 16040927463)) (lf 3359067)) (node (node (lf 1466531) (lf 9150404802561591132190) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 136353804124246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68727597867093) (lf 108856349163528) (lf 68727597867093) (lf 68727597867093)) (lf 1335452)) (node (node (lf 15772000427) (lf 117659019165736) (lf 15772000427) (lf 15772000427)) (node (lf 135804250415255) (lf 130852286480396) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456473) (lf 8560262117887677497380) (lf 136905775456473) (lf 136905775456473)) (lf 878307492667850806))) (node (node (node (lf 7158066364012550996100) (lf 1144001177240715294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107957927) (lf 864790089602433076) (lf 101717107957927) (lf 101717107957927)) (node (lf 942115) (lf 1130512369261789222) (lf 942115) (lf 942115)) (lf 3440927)) (node (node (lf 5838725143) (lf 117658213859412) (lf 5838725143) (lf 5838725143)) (node (lf 12685058221) (lf 9150548936441364922432) (lf 12685058221) (lf 12685058221)) (node (lf 13282196222757367775272) (lf 1130531063107223622) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3211625)) (node (node (lf 8412526037914533249156) (lf 1144001175227039774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933166964805) (lf 137998641561608) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117027414004498612) (lf 140750776483848) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 86866250719262)) (node (node (lf 1062952877763674276) (lf 7896017206044386557996) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6510288983) (lf 130852286480398) (lf 6510288983) (lf 6510288983)) (node (lf 1040507) (lf 129754720993328) (lf 1040507) (lf 1040507)) (lf 12885450816))) (node (node (node (lf 1006706695) (lf 1116987276057837612) (lf 1006706695) (lf 1006706695)) (node (lf 101717107974313) (lf 1144013269855109172) (lf 101717107974313) (lf 101717107974313)) (node (lf 8929278100447367282850) (lf 108862053597232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211569)) (node (node (lf 7896026205551422750854) (lf 1144052854287220860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 786504) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 140751984590875) (lf 1941613) (lf 1941613)) (lf 3309943)) (node (node (lf 127005338427527) (lf 9298275992726942973982) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249124504285601153092) (lf 127553751547912) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 140204444672231) (lf 972885277557686286) (lf 140204444672231) (lf 140204444672231)) (lf 92369916067880)) (node (node (lf 130854635823270) (lf 1144008871808434220) (lf 130854635823270) (lf 130854635823270)) (node (lf 778323) (lf 1044920335634071572) (lf 778323) (lf 778323)) (node (lf 9335178535360133824700) (lf 140751985377368) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 5637767235))) (node (node (node (lf 4899282953) (lf 98966516269108) (lf 4899282953) (lf 4899282953)) (node (lf 516147) (lf 1144014369366573110) (lf 516147) (lf 516147)) (node (lf 15906676933) (lf 138001864130628) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 990895282651873428) (lf 9297942726354516951070) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17248559289) (lf 16643981388) (lf 17248559289) (lf 17248559289)) (node (lf 140203773485231) (lf 1108015261108060268) (lf 140203773485231) (lf 140203773485231)) (lf 117660831105059)) (node (node (lf 57727112224777) (lf 810740296735686696) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135043605) (lf 90170355646476) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957162926262) (lf 1098960780235505686) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 878301994572759086)) (node (node (lf 16308953267) (lf 819750794525327406) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956932425629850) (lf 1130531059885998102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358969537) (lf 1153051261475323992) (lf 141304358969537) (lf 141304358969537)) (lf 138551552344148)))) (node (node (node (node (lf 1138821) (lf 774706007795662878) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424759956) (lf 9371909855430677545006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2089183) (lf 1130534359360454692) (lf 2089183) (lf 2089183)) (lf 3227913)) (node (node (lf 99516339626131) (lf 1144019868938387520) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 12885524544) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577847527) (lf 1130531062973005892) (lf 16577847527) (lf 16577847527)) (lf 3408225)) (node (node (lf 88255274414891845003001860) (lf 7896071241543333707806) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125357547602052) (lf 16643981408) (lf 125357547602052) (lf 125357547602052)) (node (lf 112434676557187077582389332) (lf 108863999754248) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 138549405122684)) (node (node (lf 1417261) (lf 136350717116456) (lf 1417261) (lf 1417261)) (node (lf 8191327264458147414166) (lf 17181925388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 1044926379994775590) (lf 141303956283609) (lf 141303956283609)) (lf 100066497658934))) (node (node (node (lf 2483101701) (lf 864783497901375528) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669463) (lf 9371810779537410097204) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 1062940781927301158) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 47832447049751) (lf 138548935098452) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1144019866924875840) (lf 16980091053) (lf 16980091053)) (node (lf 136355080093924) (lf 1130534361642156102) (lf 136355080093924) (lf 136355080093924)) (lf 3309933)) (node (node (lf 88858040197222780681601030) (lf 1134993975838146590) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 91269867290632) (lf 48933166964745) (lf 48933166964745)) (node (lf 69827109511283) (lf 972859988789870604) (lf 69827109511283) (lf 69827109511283)) (lf 107212987596830)) (node (node (lf 61026184060967) (lf 7896026213243641315372) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510288981) (lf 1130485979774369812) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 891820483057057840) (lf 2056427) (lf 2056427)) (lf 1144019869408149568))) (node (node (node (lf 1543626759) (lf 864786796436258862) (lf 1543626759) (lf 1543626759)) (node (lf 136901614297257) (lf 864791189114060854) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258181) (lf 127553751547952) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 5972860937) (lf 9371702681051725103134) (lf 5972860937) (lf 5972860937)) (node (lf 12819292335) (lf 1144050653250650184) (lf 12819292335) (lf 12819292335)) (node (lf 139104127639725) (lf 1130533264412213352) (lf 139104127639725) (lf 139104127639725)) (lf 3219847)) (node (node (lf 8486285992611741450374) (lf 6641602578033813061672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1958087) (lf 130852286480392) (lf 1958087) (lf 1958087)) (node (lf 136905775440055) (lf 140753461166094) (lf 136905775440055) (lf 136905775440055)) (lf 810742501865848876)) (node (node (lf 35737416622121) (lf 9298122878036193493036) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827037) (lf 1130538756333289492) (lf 1827037) (lf 1827037)) (node (lf 14093884496544365527102) (lf 140753998643318) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 13087014988))) (node (node (node (lf 1206988890263601156) (lf 864791194482769974) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 94905178124558540946620442) (lf 9150548930943806783542) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15369543845) (lf 138003206307928) (lf 15369543845) (lf 15369543845)) (lf 3211591)) (node (node (lf 10551960982613777399822) (lf 810734799445983262) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 581699) (lf 1144052852273938508) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 1130538762775740532) (lf 16040911023) (lf 16040911023)) (lf 107214061928494)) (node (node (lf 128104447402149) (lf 9371765736944066543656) (lf 128104447402149) (lf 128104447402149)) (node (lf 102762974708232082422267924) (lf 10402267148) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528440393817) (lf 1153029266813255702) (lf 66528440393817) (lf 66528440393817)) (lf 95668450951214)) (node (node (lf 64324987297813) (lf 9297978763947629002798) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 747687708499165220) (lf 8389402717) (lf 8389402717)) (lf 1157564759124410560) (lf 117660831187030)))) (node (node (node (node (lf 1204359) (lf 864778000343236638) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348696) (lf 140754334023716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162383)) (node (node (lf 98966516703378) (lf 139648446742600) (lf 98966516703378) (lf 98966516703378)) (node (lf 8389140541) (lf 963875879145603136) (lf 8389140541) (lf 8389140541)) (node (lf 16577781927) (lf 1130534361507938372) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 99517145063557) (lf 9371810767442782191646) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504451858498) (lf 139654620758136) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 139104664576181) (lf 891820483057057800) (lf 139104664576181) (lf 139104664576181)) (lf 774708756708950046)) (node (node (lf 59926403915789) (lf 6715398563727063498796) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 12349300750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185305) (lf 140749837746214) (lf 141303956185305) (lf 141303956185305)) (lf 107215269199936))) (node (node (node (lf 2483200005) (lf 783720903631814700) (lf 2483200005) (lf 2483200005)) (node (lf 135801968320663) (lf 963869282075770932) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990887) (lf 1130537658029604902) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 100615985488007) (lf 1135024764311535702) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592311) (lf 9372062987713613070400) (lf 4362592311) (lf 4362592311)) (node (lf 136355080093864) (lf 140750777180230) (lf 136355080093864) (lf 136355080093864)) (lf 3482023)) (node (node (lf 100617059377319) (lf 9150548917749667250206) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259970569) (lf 12349300744) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826975031351) (lf 1044953867785797644) (lf 69826975031351) (lf 69826975031351)) (lf 10603749406)) (node (node (lf 61026049810447) (lf 9371810775139363586092) (lf 61026049810447) (lf 61026049810447)) (node (lf 8120967257) (lf 85222083657748) (lf 8120967257) (lf 8120967257)) (node (lf 14020088513050138345532) (lf 1071975465952673840) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 13086916680))) (node (node (node (lf 4764917767) (lf 963865988238589998) (lf 4764917767) (lf 4764917767)) (node (lf 1116998273120780468) (lf 9298023804341949300790) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7852564549) (lf 130852286480432) (lf 7852564549) (lf 7852564549)) (lf 3350935)) (node (node (lf 153937533632520) (lf 94568603549726) (lf 153937533632520) (lf 153937533632520)) (node (lf 17114325167) (lf 138546787287116) (lf 17114325167) (lf 17114325167)) (node (lf 130307833233580) (lf 1130537662458789992) (lf 130307833233580) (lf 130307833233580)) (lf 3441021)) (node (node (lf 26940786663461) (lf 94569274638376) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 135250333057032) (lf 1728595) (lf 1728595)) (node (lf 140204310323415) (lf 1153040261795479572) (lf 140204310323415) (lf 140204310323415)) (lf 107213927055404)) (node (node (lf 1369129474381414440) (lf 9372062976718496792620) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 140204310388959) (lf 8560262135479863541828) (lf 140204310388959) (lf 140204310388959)) (lf 117660831105108))) (node (node (node (lf 9961448981879698046982) (lf 100066027896886) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548443) (lf 1144014369366736950) (lf 1548443) (lf 1548443)) (node (lf 7047274567) (lf 138004548485228) (lf 7047274567) (lf 7047274567)) (lf 3457353)) (node (node (lf 1581215) (lf 9150395795362336374814) (lf 1581215) (lf 1581215)) (node (lf 1630403) (lf 1135024762163740756) (lf 1630403) (lf 1630403)) (node (lf 7986913395) (lf 101165136265224) (lf 7986913395) (lf 7986913395)) (lf 107215269888064)) (node (node (lf 1044936279962468516) (lf 963862685005971496) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48934106488855) (lf 107762541953036) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264484952) (lf 747687701318516772) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 13087653934)) (node (node (lf 11363716799950764670996) (lf 864786792409727022) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 16980353181) (lf 101166076878884) (lf 16980353181) (lf 16980353181)) (lf 3162371) (lf 1597536)))) (node (node (node (node (lf 1335435) (lf 86871888363550) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503578646) (lf 819754093328646196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 843877) (lf 138001058676774) (lf 843877) (lf 843877)) (lf 3375385)) (node (node (lf 2080563219) (lf 1278028) (lf 2080563219) (lf 2080563219)) (node (lf 12953559221) (lf 1135012667535818816) (lf 12953559221) (lf 12953559221)) (node (lf 13282196222757368004680) (lf 140754334285892) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3228003)) (node (node (lf 125906229436549) (lf 86867861667870) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 16844423176) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104664461493) (lf 140750642249736) (lf 139104664461493) (lf 139104664461493)) (lf 819744752982736926)) (node (node (lf 103365704237220) (lf 9371729710346070769708) (lf 103365704237220) (lf 103365704237220)) (node (lf 66526426882133) (lf 108862053597198) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 1153040263003439142) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 963877535526600768))) (node (node (node (lf 13221666949) (lf 94568469594156) (lf 13221666949) (lf 13221666949)) (node (lf 9076626847213796245654) (lf 117659824472116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1925315) (lf 12349300784) (lf 1925315) (lf 1925315)) (lf 3391789)) (node (node (lf 819742003734659206) (lf 16644276344) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 688200) (lf 4228309023) (lf 4228309023)) (node (lf 15906726091) (lf 1062968269717995608) (lf 15906726091) (lf 15906726091)) (lf 3162487)) (node (node (lf 127005875314855) (lf 1144001175227203614) (lf 127005875314855) (lf 127005875314855)) (node (lf 1925323) (lf 108862053597192) (lf 1925323) (lf 1925323)) (node (lf 113039213249465437307715638) (lf 140748628738062) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 1135014319085289502)) (node (node (lf 104465350082726) (lf 94563637755948) (lf 104465350082726) (lf 104465350082726)) (node (lf 2031833) (lf 1130511268542185492) (lf 2031833) (lf 2031833)) (node (lf 139104664527069) (lf 140750643200068) (lf 139104664527069) (lf 139104664527069)) (lf 136350381572168))) (node (node (node (lf 13356032135) (lf 1135002774078980142) (lf 13356032135) (lf 13356032135)) (node (lf 516157) (lf 963870381587398710) (lf 516157) (lf 516157)) (node (lf 16443580645) (lf 138005219033136) (lf 16443580645) (lf 16443580645)) (lf 3473729)) (node (node (lf 1269907) (lf 783713202218582046) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 1135024762163740748) (lf 175926223028284) (lf 175926223028284)) (node (lf 69826438324271) (lf 140754334580840) (lf 69826438324271) (lf 69826438324271)) (lf 3383707)) (node (node (lf 57727649128487) (lf 7895990182247599030312) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089988771729391762) (lf 10401988620) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372063017957968363734) (lf 747680004737122326) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 1116987276527599660)) (node (node (lf 12282405043) (lf 7896017207143898185774) (lf 12282405043) (lf 12282405043)) (node (lf 2056403) (lf 882790749182656534) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 1153051260133146692) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1597524))) (node (node (node (lf 1543675923) (lf 1144014371380248630) (lf 1543675923) (lf 1543675923)) (node (lf 1564827) (lf 105558754000960) (lf 1564827) (lf 1564827)) (node (lf 7449927719) (lf 138005219573878) (lf 7449927719) (lf 7449927719)) (lf 3490133)) (node (node (lf 319523) (lf 819741998700740638) (lf 319523) (lf 319523)) (node (lf 55531042086981) (lf 139646433230932) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577880275) (lf 91262686642184) (lf 16577880275) (lf 16577880275)) (lf 13087506516)) (node (node (lf 127555698237604) (lf 1144006672785145896) (lf 127555698237604) (lf 127555698237604)) (node (lf 119311441748167) (lf 127553751547916) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 972867685371478052) (lf 136905775554745) (lf 136905775554745)) (lf 98966986031156)) (node (node (lf 134702859493557) (lf 95663149383726) (lf 134702859493557) (lf 134702859493557)) (node (lf 8523620447) (lf 891802896575283236) (lf 8523620447) (lf 8523620447)) (lf 3260675) (lf 16644595832))))) (node (node (node (node (node (lf 286731) (lf 1144050655733727352) (lf 286731) (lf 286731)) (node (lf 134702322458773) (lf 117659421818926) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827031) (lf 1062939682415673380) (lf 1827031) (lf 1827031)) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 12886179904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 105558754033728) (lf 1400987) (lf 1400987)) (node (lf 16577798375) (lf 972885282054144068) (lf 16577798375) (lf 16577798375)) (lf 3391835)) (node (node (lf 1351717) (lf 9371765731446508404766) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 138552827412566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68727597867061) (lf 127550328537096) (lf 68727597867061) (lf 68727597867061)) (lf 1278019)) (node (node (lf 11745452171) (lf 9298122875837170237480) (lf 11745452171) (lf 11745452171)) (node (lf 118211661586583) (lf 134150821412876) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 1153040262869221412) (lf 136905775456441) (lf 136905775456441)) (lf 107214598111286))) (node (node (node (lf 1089541) (lf 774711505353801768) (lf 1089541) (lf 1089541)) (node (lf 105015777091751) (lf 864790090944610356) (lf 105015777091751) (lf 105015777091751)) (node (lf 106994141370981130044981282) (lf 1130522264866586662) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 5838921751) (lf 10469769300) (lf 5838921751) (lf 5838921751)) (node (lf 12685058205) (lf 9298122889031309770816) (lf 12685058205) (lf 12685058205)) (node (lf 13282196222757233557544) (lf 1062958374113345606) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3260777)) (node (node (lf 8412526040113556504708) (lf 86867861733406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 85222217662472) (lf 57729259987013) (lf 57729259987013)) (node (lf 1135041812513980596) (lf 1044953867785797640) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107212987498526)) (node (node (lf 129754989961380) (lf 98967589650476) (lf 129754989961380) (lf 129754989961380)) (node (lf 8120901719) (lf 138004682096654) (lf 8120901719) (lf 8120901719)) (node (lf 2072827) (lf 134152767569968) (lf 2072827) (lf 2072827)) (lf 1116998271643877440))) (node (node (node (lf 1543577607) (lf 1144008873822109740) (lf 1543577607) (lf 1543577607)) (node (lf 136901614297269) (lf 136351522422836) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 138001997414448) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 1543675913) (lf 6420223629252828135454) (lf 1543675913) (lf 1543675913)) (node (lf 12953575607) (lf 136347495694408) (lf 12953575607) (lf 12953575607)) (node (lf 68726792478797) (lf 140751985139800) (lf 68726792478797) (lf 68726792478797)) (lf 3424633)) (node (node (lf 127005875298439) (lf 9372062969021915398174) (lf 127005875298439) (lf 127005875298439)) (node (lf 12249124496039062568972) (lf 138004279394312) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 140204444672215) (lf 1044953867785797646) (lf 140204444672215) (lf 140204444672215)) (lf 11275624488)) (node (node (lf 1071961176664260774) (lf 963864884700430380) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1007711) (lf 1130531059751780372) (lf 1007711) (lf 1007711)) (node (lf 2089087) (lf 140753059119208) (lf 2089087) (lf 2089087)) (lf 13086916684))) (node (node (node (lf 9740205152082650513412) (lf 12080873524) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 516123) (lf 12214501430) (lf 516123) (lf 516123)) (node (lf 15906676901) (lf 108864000450630) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 1302559) (lf 9371729702649489375262) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 16912449612) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040943791) (lf 140754334613612) (lf 16040943791) (lf 16040943791)) (lf 107212988186654)) (node (node (lf 57727649128457) (lf 98967321215016) (lf 57727649128457) (lf 57727649128457)) (node (lf 102762974726248130400632900) (lf 137999715434508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372058511608756486326) (lf 1107967979624464406) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 864786796906020910)) (node (node (lf 8929043885775664726162) (lf 819750794793762862) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810525) (lf 1062934734277804054) (lf 1810525) (lf 1810525)) (node (lf 141304224751809) (lf 1153056759033544792) (lf 141304224751809) (lf 141304224751809)) (lf 139648916504660)))) (node (node (node (node (lf 1204357) (lf 783713207050420254) (lf 1204357) (lf 1204357)) (node (lf 9002839869819446395028) (lf 11677728814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826975) (lf 1098968479434702884) (lf 1826975) (lf 1826975)) (lf 3293449)) (node (node (lf 99516339626117) (lf 10469605448) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 1116998268757835840) (lf 1548349) (lf 1548349)) (node (lf 16040911047) (lf 1062957274601717828) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 88255274414894044026257412) (lf 864777996316704798) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125357547602052) (lf 16912449632) (lf 125357547602052) (lf 125357547602052)) (node (lf 112434676557187077582389300) (lf 118759604551688) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 138551552606332)) (node (node (lf 26941055082509) (lf 138549740404776) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571222) (lf 90170355646478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 1062940778772693030) (lf 136905641238745) (lf 136905641238745)) (lf 12215148598))) (node (node (node (lf 4630585349) (lf 92369446404136) (lf 4630585349) (lf 4630585349)) (node (lf 100617327796375) (lf 98961684234292) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 100615985488019) (lf 139648446742612) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091037) (lf 136352327729216) (lf 16980091037) (lf 16980091037)) (node (lf 1117020816129425576) (lf 1098987171132375110) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3162479)) (node (node (lf 88859811084653856798556166) (lf 1144001175227105310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 137999849668616) (lf 57729259986953) (lf 57729259986953)) (node (lf 69827109511255) (lf 140747554865164) (lf 69827109511255) (lf 69827109511255)) (lf 963877533244899358)) (node (node (lf 61026184060943) (lf 100067101294636) (lf 61026184060943) (lf 61026184060943)) (node (lf 5973385289) (lf 738675560972320788) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 1044942872669356080) (lf 2072701) (lf 2072701)) (lf 1144021520621748288))) (node (node (node (lf 2617368583) (lf 95667981189166) (lf 2617368583) (lf 2617368583)) (node (lf 106115288703145) (lf 7896071254737473241142) (lf 106115288703145) (lf 106115288703145)) (node (lf 7047258149) (lf 138004279394352) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 153933104447496) (lf 7084324430306089467934) (lf 153933104447496) (lf 153933104447496)) (node (lf 12819292319) (lf 117653516222540) (lf 12819292319) (lf 12819292319)) (node (lf 139104127590573) (lf 1071984265065775208) (lf 139104127590573) (lf 139104127590573)) (lf 3375485)) (node (node (lf 8486322021408760414342) (lf 774711499716657192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1958111) (lf 138004682096648) (lf 1958111) (lf 1958111)) (node (lf 136905775308983) (lf 9002758786880050085908) (lf 136905775308983) (lf 136905775308983)) (lf 819749701120606252)) (node (node (lf 35737416605737) (lf 9371909854331165917228) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810643) (lf 140754333892628) (lf 1810643) (lf 1810643)) (node (lf 141304358953199) (lf 7969885260326791331908) (lf 141304358953199) (lf 141304358953199)) (lf 622627))) (node (node (node (lf 9887797121270128132100) (lf 100066027733046) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564861) (lf 9371909859828724056118) (lf 1564861) (lf 1564861)) (node (lf 1892455) (lf 127555698122856) (lf 1892455) (lf 1892455)) (lf 3227975)) (node (node (lf 999903581552459926) (lf 810734799982854174) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 117654187327572) (lf 614467) (lf 614467)) (node (lf 17114718383) (lf 140754334679156) (lf 17114718383) (lf 17114718383)) (lf 100066498150454)) (node (node (lf 128105521160359) (lf 105564391079976) (lf 128105521160359) (lf 128105521160359)) (node (lf 102762974726248130400518164) (lf 16844718092) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440295513) (lf 9002983967960930648086) (lf 66528440295513) (lf 66528440295513)) (lf 95662344003630)) (node (node (lf 11363464594523139899412) (lf 9371765740242601426990) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749)) (lf 141304291885248) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 86871888199710) (lf 1335431) (lf 1335431)) (node (lf 65424633159703) (lf 139649654702126) (lf 65424633159703) (lf 65424633159703)) (node (lf 193520556818524) (lf 91269867372582) (lf 193520556818524) (lf 193520556818524)) (lf 3211535)) (node (node (lf 98966046916740) (lf 10469670988) (lf 98966046916740) (lf 98966046916740)) (node (lf 4094074925) (lf 105559559405632) (lf 4094074925) (lf 4094074925)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 125906229469349) (lf 86867861635102) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027664485213765386246) (lf 139654889193596) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 139104933028069) (lf 972885277557686280) (lf 139104933028069) (lf 139104933028069)) (lf 878296495940796446)) (node (node (lf 90673421238059478307651620) (lf 783720898263105580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777753) (lf 16845832206) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 7969876236634862157862) (lf 141303956185273) (lf 141303956185273)) (lf 105564055633984))) (node (node (node (lf 4630683653) (lf 810742501396086828) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 12080218164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547)) (lf 3309863)) (node (node (lf 118208171532423) (lf 1278048) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592303) (lf 9372081002112122585152) (lf 4362592303) (lf 4362592303)) (node (lf 136355080077480) (lf 140754334302278) (lf 136355080077480) (lf 136355080077480)) (lf 3178869)) (node (node (lf 96218610196615) (lf 9298122870339612098590) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745161) (lf 16845832200) (lf 57730333745161) (lf 57730333745161)) (node (lf 113039213253971786519461942) (lf 140751984590860) (lf 113039213253971786519461942) (lf 113039213253971786519461942)) (lf 13087522846)) (node (node (lf 61026049777679) (lf 94563100852268) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120901705) (lf 137998641790996) (lf 8120901705) (lf 8120901705)) (node (lf 114852565098911132447113276) (lf 140751984590896) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 117660831105096))) (node (node (node (lf 4765048839) (lf 95667981385774) (lf 4765048839) (lf 4765048839)) (node (lf 1116994424628740264) (lf 100062001168438) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 7852564517) (lf 134150821412912) (lf 7852564517) (lf 7852564517)) (lf 3375425)) (node (node (lf 253979) (lf 9371720695450234617886) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 139646433132620) (lf 17114325151) (lf 17114325151)) (node (lf 138554371817644) (lf 1108013062084804712) (lf 138554371817644) (lf 138554371817644)) (lf 3506557)) (node (node (lf 22542605918217) (lf 9371720700947792756776) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 138005219033096) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323383) (lf 1153051256911921172) (lf 140204310323383) (lf 140204310323383)) (lf 94568939520044)) (node (node (lf 1466419) (lf 9372080991117006307372) (lf 1466419) (lf 1466419)) (node (lf 2056415) (lf 85222217875478) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 8781623064364780814404) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 10939531348))) (node (node (node (lf 1215988393071165446) (lf 12215091254) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2056381) (lf 136351656640566) (lf 2056381) (lf 2056381)) (node (lf 7047274535) (lf 130854233006190) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 1581213) (lf 9297969747952281223198) (lf 1581213) (lf 1581213)) (node (lf 1663171) (lf 1144031961552699476) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 972859988789870600) (lf 16577896691) (lf 16577896691)) (lf 13087506504)) (node (node (lf 127554691580068) (lf 11274879016) (lf 127554691580068) (lf 127554691580068)) (node (lf 65426915254295) (lf 108862053597196) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693419988130267224) (lf 828753601907441700) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1116988376039227438)) (node (node (lf 101716973740197) (lf 105564793733166) (lf 101716973740197) (lf 101716973740197)) (node (lf 16913244316) (lf 138001058660388) (lf 16913244316) (lf 16913244316)) (lf 3187075) (lf 136350381572192)))) (node (node (node (node (lf 1597579) (lf 10604478494) (lf 1597579) (lf 1597579)) (node (lf 11437512780695877238806) (lf 819754094670823476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 942183) (lf 882796796832153638) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 3691175955) (lf 136349911810124) (lf 3691175955) (lf 3691175955)) (node (lf 12953559213) (lf 1144019866924777536) (lf 12953559213) (lf 12953559213)) (node (lf 13282196222757368004648) (lf 972886381565771846) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309923)) (node (node (lf 6641602578041397330052) (lf 10603823134) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 10401988616) (lf 15503909063) (lf 15503909063)) (node (lf 1135043461982863588) (lf 972886377069330440) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878301993499017246)) (node (node (lf 1062952877763674276) (lf 6715425585324827770924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5973401685) (lf 127553751547918) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 1153052357631524902) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 105564055797824))) (node (node (node (lf 13221798021) (lf 94568469659692) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651826838) (lf 9371909858729212428340) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925283) (lf 16845832240) (lf 1925283) (lf 1925283)) (lf 3457325)) (node (node (lf 963857191810515078) (lf 16912711804) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341879) (lf 136347495596104) (lf 8523341879) (lf 8523341879)) (node (lf 15906726059) (lf 1130534362850115672) (lf 15906726059) (lf 15906726059)) (lf 3211639)) (node (node (lf 127004935774343) (lf 136350046027806) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663115) (lf 138001997414408) (lf 1663115) (lf 1663115)) (node (lf 140204444672243) (lf 118753161773070) (lf 140204444672243) (lf 140204444672243)) (lf 1144003926154002462)) (node (node (lf 1071961176664260774) (lf 11543347244) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778333) (lf 891797948303196180) (lf 778333) (lf 778333)) (node (lf 9445872513900345131196) (lf 972886383511928902) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 136352529055816))) (node (node (node (lf 108862792450183) (lf 864790094971142196) (lf 108862792450183) (lf 108862792450183)) (node (lf 499763) (lf 12214435894) (lf 499763) (lf 499763)) (node (lf 15638241477) (lf 17181138992) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 1269899) (lf 7895990176750040891422) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 1144031961552699468) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 69826438291503) (lf 1071986464089030764) (lf 69826438291503) (lf 69826438291503)) (lf 3441023)) (node (node (lf 57727112241161) (lf 783718700582027304) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327403610181) (lf 85222083428364) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372063017957968363702) (lf 828753600967917590) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 1135001675037114412)) (node (node (lf 12148170899) (lf 98967723868206) (lf 12148170899) (lf 12148170899)) (node (lf 1728667) (lf 891797948437413910) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 8560262136579375169606) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 136350381572180))) (node (node (node (lf 10134659219) (lf 105563585839168) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 105559559307328) (lf 2056383) (lf 2056383)) (node (lf 7986798663) (lf 17181376667) (lf 7986798663) (lf 7986798663)) (lf 3359063)) (node (node (lf 1351843) (lf 7896026205547059920926) (lf 1351843) (lf 1351843)) (node (lf 46734412128261) (lf 14362083414) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577880243) (lf 101166210138120) (lf 16577880243) (lf 16577880243)) (lf 117658684194902)) (node (node (lf 3154485291) (lf 11274911784) (lf 3154485291) (lf 3154485291)) (node (lf 122610110881991) (lf 138004279394316) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956300009) (lf 1044925280483147812) (lf 141303956300009) (lf 141303956300009)) (lf 1116991674574110772)) (node (node (lf 101716973625493) (lf 1116988373153185838) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338079) (lf 1130512369127571492) (lf 6510338079) (lf 6510338079)) (lf 3293443) (lf 16912769148))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052856904466556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6936804533563976614036) (lf 9150548926545760272430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114587351) (lf 1130533259848810532) (lf 17114587351) (lf 17114587351)) (lf 3178761)) (node (node (lf 1220629) (lf 1116998271174115392) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 963875879145537600) (lf 2056363) (lf 2056363)) (node (lf 15638257863) (lf 1130522266879852612) (lf 15638257863) (lf 15638257863)) (lf 3318163)) (node (node (lf 29140078370853) (lf 864777994974527518) (lf 29140078370853) (lf 29140078370853)) (node (lf 15302435010) (lf 139652339056726) (lf 15302435010) (lf 15302435010)) (node (lf 66528305913909) (lf 17180262408) (lf 66528305913909) (lf 66528305913909)) (lf 1597596)) (node (node (lf 15772016811) (lf 11275075624) (lf 15772016811) (lf 15772016811)) (node (lf 135804116066455) (lf 138005084798988) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775325369) (lf 101166210220070) (lf 136905775325369) (lf 136905775325369)) (lf 100066497560630))) (node (node (node (lf 872488965) (lf 783718704608559144) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 105565196386356) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1044926383417786406) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 30238650327059) (lf 1278036) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091061) (lf 12885688384) (lf 16980091061) (lf 16980091061)) (node (lf 136904835915945) (lf 1130533262130511942) (lf 136904835915945) (lf 136904835915945)) (lf 3309929)) (node (node (lf 1368103) (lf 10603888670) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 137998775795720) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135043461982748852) (lf 140751984590856) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 107212987531294)) (node (node (lf 1433647) (lf 7084369473998944649260) (lf 1433647) (lf 1433647)) (node (lf 53332287332425) (lf 17181138958) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 135252279214128) (lf 2089211) (lf 2089211)) (lf 1135012670153392192))) (node (node (node (lf 2617319431) (lf 810743600907714606) (lf 2617319431) (lf 2617319431)) (node (lf 106115288719529) (lf 138550545711156) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315726437) (lf 118757658394672) (lf 7315726437) (lf 7315726437)) (lf 3391797)) (node (node (lf 5972877333) (lf 756691605259616286) (lf 5972877333) (lf 5972877333)) (node (lf 12953575599) (lf 139646433230920) (lf 12953575599) (lf 12953575599)) (node (lf 68726792233005) (lf 140754334449752) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 6715398561535624495238) (lf 9372080983420424912926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249124504285601103884) (lf 129752774836232) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 140204444672183) (lf 1071975465952673806) (lf 140204444672183) (lf 140204444672183)) (lf 783720904101576748)) (node (node (lf 26941189365801) (lf 117659287601196) (lf 26941189365801) (lf 26941189365801)) (node (lf 680011) (lf 1062934734143586324) (lf 680011) (lf 680011)) (node (lf 14093884496544902529118) (lf 140753461772398) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 117660831105100))) (node (node (node (lf 1006739467) (lf 1135006072613863476) (lf 1006739467) (lf 1006739467)) (node (lf 1007679) (lf 963870382258569270) (lf 1007679) (lf 1007679)) (node (lf 16443547845) (lf 138001998348358) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 10551816850382935736334) (lf 6715425577628246376478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1597507) (lf 1135043453861691468) (lf 1597507) (lf 1597507)) (node (lf 17114718439) (lf 1108016360619688046) (lf 17114718439) (lf 17114718439)) (lf 94568940011564)) (node (node (lf 10920688686960707141640) (lf 819747497601056808) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 102762089264516544363790356) (lf 91269867290636) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2039929) (lf 972878684648833046) (lf 2039929) (lf 2039929)) (lf 878307492130979886)) (node (node (lf 1482805) (lf 819750796135940142) (lf 1482805) (lf 1482805)) (node (lf 6510321749) (lf 1071941933532561430) (lf 6510321749) (lf 6510321749)) (lf 141304291885304) (lf 139651063988308)))) (node (node (node (node (lf 1335429) (lf 810734804814692382) (lf 1335429) (lf 1335429)) (node (lf 9002857884217955877012) (lf 1144009971320225838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587295) (lf 1130537657895387172) (lf 17114587295) (lf 17114587295)) (lf 3326217)) (node (node (lf 810733704834072708) (lf 10469670984) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575925) (lf 1135012667535753280) (lf 4362575925) (lf 4362575925)) (node (lf 16040911015) (lf 1130533261996294212) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 99517413531813) (lf 105563719991326) (lf 99517413531813) (lf 99517413531813)) (node (lf 125357547602052) (lf 17046683744) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104933028083) (lf 127555697704968) (lf 139104933028083) (lf 139104933028083)) (lf 139648916750462)) (node (node (lf 59926672416805) (lf 139649252048936) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076770979996205891734) (lf 91269867290638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641238713) (lf 1098969576328527910) (lf 136905641238713) (lf 136905641238713)) (lf 1116992774085738550))) (node (node (node (lf 2483134469) (lf 11275567144) (lf 2483134469) (lf 2483134469)) (node (lf 135801968418983) (lf 1116991671688036404) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 1071947981182058534) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 118208171532435) (lf 14362574934) (lf 118208171532435) (lf 118208171532435)) (node (lf 9298023808193998979228) (lf 138551351017536) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108541542568) (lf 1130537660177088582) (lf 128108541542568) (lf 128108541542568)) (lf 3285391)) (node (node (lf 88859811120682653817520134) (lf 963857188119035934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745221) (lf 10402267144) (lf 57730333745221) (lf 57730333745221)) (node (lf 69827109511223) (lf 12348424204) (lf 69827109511223) (lf 69827109511223)) (lf 89620801650718)) (node (node (lf 25841409253391) (lf 7896071249239915102252) (lf 25841409253391) (lf 25841409253391)) (node (lf 8120901717) (lf 747682760227078164) (lf 8120901717) (lf 8120901717)) (node (lf 14020088513050675347548) (lf 1044943972181000240) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 13086851144))) (node (node (node (lf 4764852231) (lf 95667981221934) (lf 4764852231) (lf 4764852231)) (node (lf 136902151184565) (lf 864791190456238134) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315693637) (lf 129752774836272) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 153937533648916) (lf 774706002426953758) (lf 153937533648916) (lf 153937533648916)) (node (lf 17114325175) (lf 688204) (lf 17114325175) (lf 17114325175)) (node (lf 138554371817700) (lf 1130534363923857512) (lf 138554371817700) (lf 138554371817700)) (lf 3391869)) (node (node (lf 8486322024707295297670) (lf 774711499985092648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040681671) (lf 134150821412872) (lf 16040681671) (lf 16040681671)) (node (lf 140204310421719) (lf 101165002260500) (lf 140204310421719) (lf 140204310421719)) (lf 107213927022636)) (node (node (lf 11215908654132681343016) (lf 11543511084) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056413) (lf 738675561106538518) (lf 2056413) (lf 2056413)) (node (lf 141304358953151) (lf 8560181070686570725444) (lf 141304358953151) (lf 141304358953151)) (lf 1597516))) (node (node (node (lf 25840603750411) (lf 100066027798582) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548467) (lf 12214599734) (lf 1548467) (lf 1548467)) (node (lf 7449944167) (lf 138004280049768) (lf 7449944167) (lf 7449944167)) (lf 3293511)) (node (node (lf 1302685) (lf 810734800788160542) (lf 1302685) (lf 1302685)) (node (lf 680003) (lf 14362001492) (lf 680003) (lf 680003)) (node (lf 1144045712696983726) (lf 140754334695542) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 107214598799414)) (node (node (lf 128105521160357) (lf 9298023796645367906344) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 12349300748) (lf 1761367) (lf 1761367)) (node (lf 66528306077785) (lf 1153040261929697302) (lf 66528306077785) (lf 66528306077785)) (lf 95668451147822)) (node (node (lf 11363716799950764785684) (lf 864786791067549742) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8389369941) (lf 90170355744804) (lf 8389369941) (lf 8389369941)) (lf 141304291852480) (lf 786467)))) (node (node (node (node (lf 1597575) (lf 86871888265246) (lf 1597575) (lf 1597575)) (node (lf 11437260579116744491030) (lf 9372062977818008420398) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520556818520) (lf 137999849750566) (lf 193520556818520) (lf 193520556818520)) (lf 3244303)) (node (node (lf 98966516703364) (lf 117658213859404) (lf 98966516703364) (lf 98966516703364)) (node (lf 8389107765) (lf 12885590080) (lf 8389107765) (lf 8389107765)) (node (lf 1908841) (lf 1130538759554515012) (lf 1908841) (lf 1908841)) (lf 3162467)) (node (node (lf 99517413499013) (lf 86867056361502) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 9372081032898448162936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104933028021) (lf 1044942872669356040) (lf 139104933028021) (lf 139104933028021)) (lf 810737553727979550)) (node (node (lf 130303739125925) (lf 7895990184446622285868) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287348821) (lf 107762541953038) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956054201) (lf 8560262118987189125158) (lf 141303956054201) (lf 141303956054201)) (lf 105564055699520))) (node (node (node (lf 4630814725) (lf 819749700650844204) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 1116991671688069172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892515) (lf 140748629696550) (lf 1892515) (lf 1892515)) (lf 3326247)) (node (node (lf 118209782210711) (lf 136349911810144) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592287) (lf 5637767240) (lf 4362592287) (lf 4362592287)) (node (lf 7449976939) (lf 1044953871208480856) (lf 7449976939) (lf 7449976939)) (lf 3195253)) (node (node (lf 127005338443943) (lf 9371909846634584522782) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098123534404) (lf 107762541953032) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 113038991888536552793096246) (lf 101165136265230) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1116982328389730334)) (node (node (lf 91277957943850287122169894) (lf 94563637723180) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777878) (lf 138001058529300) (lf 1777878) (lf 1777878)) (node (lf 141304224719085) (lf 140753461166128) (lf 141304224719085) (lf 141304224719085)) (lf 6443040835))) (node (node (node (lf 11208417415) (lf 11678220334) (lf 11208417415) (lf 11208417415)) (node (lf 1116998273120780456) (lf 1116992771199664182) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6778560549) (lf 138005084799024) (lf 6778560549) (lf 6778560549)) (lf 3408193)) (node (node (lf 1286299) (lf 6641611579735509680158) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 14362001484) (lf 1581121) (lf 1581121)) (node (lf 138554371768492) (lf 1130538761970434152) (lf 138554371768492) (lf 138554371768492)) (lf 3539325)) (node (node (lf 57727112241189) (lf 6715398561528040243240) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309215443) (lf 17181138952) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 738672805482364950) (lf 140204310192311) (lf 140204310192311)) (lf 11544059948)) (node (node (lf 3691421747) (lf 6715425586424339398702) (lf 3691421747) (lf 3691421747)) (node (lf 1826971) (lf 101165472858134) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 1153040265016705092) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 6443139139))) (node (node (node (lf 1215997189164187654) (lf 1116992773615976502) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564851) (lf 138550679928886) (lf 1564851) (lf 1564851)) (node (lf 7986864231) (lf 138004682702958) (lf 7986864231) (lf 7986864231)) (lf 3391829)) (node (node (lf 12886196380) (lf 9371756724247253647390) (lf 12886196380) (lf 12886196380)) (node (lf 1728707) (lf 786516) (lf 1728707) (lf 1728707)) (node (lf 16443662547) (lf 90163174998024) (lf 16443662547) (lf 16443662547)) (lf 13087506508)) (node (node (lf 1044936279962468516) (lf 1116985074618269736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 65426780905495) (lf 138001997414412) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956300021) (lf 7969741127546529169444) (lf 141303956300021) (lf 141303956300021)) (lf 864790095440904244)) (node (node (lf 99517816152213) (lf 9298023799943902789678) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (lf 3195139) (lf 138549404860512)))) (node (node (node (node (lf 1335443) (lf 1116979579476443166) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503480342) (lf 100067638165556) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 843843) (lf 1130511269750145062) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 2080563207) (lf 138548935098444) (lf 2080563207) (lf 2080563207)) (node (lf 12953559197) (lf 963875879816708160) (lf 12953559197) (lf 12953559197)) (node (lf 13282128667113555558440) (lf 1130522267014070342) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342691)) (node (node (lf 8412526040113757855906) (lf 1116979577060163614) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 16844439560) (lf 14430036103) (lf 14430036103)) (node (lf 9298276040563618513076) (lf 1044943972181000200) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 864780749256523806)) (node (node (lf 129753983303844) (lf 810742496027377708) (lf 129753983303844) (lf 129753983303844)) (node (lf 53332287348809) (lf 138004279394318) (lf 53332287348809) (lf 53332287348809)) (node (lf 9187586568371679461560) (lf 107764488110128) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 12885426211))) (node (node (node (lf 107763146588293) (lf 94568469757996) (lf 107763146588293) (lf 107763146588293)) (node (lf 9076653868811560468630) (lf 12080382004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990851) (lf 107762541953072) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 963870386419851410) (lf 17046929534) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228243487) (lf 138546787287112) (lf 4228243487) (lf 4228243487)) (node (lf 16040943787) (lf 1130537661385048152) (lf 16040943787) (lf 16040943787)) (lf 3252619)) (node (node (lf 100617059360903) (lf 138549069316126) (lf 100617059360903) (lf 100617059360903)) (node (lf 42336231399437) (lf 118757658394632) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775538391) (lf 17180262414) (lf 136905775538391) (lf 136905775538391)) (lf 1144021518340046878)) (node (node (lf 130853629149350) (lf 1116987273641558060) (lf 130853629149350) (lf 130853629149350)) (node (lf 761939) (lf 1130512368053829652) (lf 761939) (lf 761939)) (node (lf 9445872513900345000124) (lf 140750777417798) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 138551552344136))) (node (node (node (lf 4899020807) (lf 98966516105268) (lf 4899020807) (lf 4899020807)) (node (lf 499739) (lf 1116992771199696950) (lf 499739) (lf 499739)) (node (lf 15638241445) (lf 17181925424) (lf 15638241445) (lf 15638241445)) (lf 3522881)) (node (node (lf 14832345237) (lf 95668115193886) (lf 14832345237) (lf 14832345237)) (node (lf 175926223028272) (lf 786508) (lf 175926223028272) (lf 175926223028272)) (node (lf 1648378493627318318) (lf 1130534364192292972) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3506559)) (node (node (lf 26940786647049) (lf 95668786282536) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933972254741) (lf 137998641561612) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372063017957968232630) (lf 101165136478230) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1144021519279570988)) (node (node (lf 16308936883) (lf 9297969756748374245422) (lf 16308936883) (lf 16308936883)) (node (lf 2056395) (lf 972862741730230294) (lf 2056395) (lf 2056395)) (node (lf 141304359002361) (lf 1153040265150922822) (lf 141304359002361) (lf 141304359002361)) (lf 136352529055828))) (node (node (node (lf 12013707411) (lf 105563585871936) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 12885491776) (lf 1466539) (lf 1466539)) (node (lf 7986798631) (lf 17181925560) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 1368227) (lf 819742000042917918) (lf 1368227) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 1117010363385905238) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224480056519836713138) (lf 12348424200) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 117660831678550)) (node (node (lf 11745468587) (lf 92365419872296) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415303) (lf 129752774836236) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956299993) (lf 140748494602276) (lf 141303956299993) (lf 141303956299993)) (lf 1135006073083625524)) (node (node (lf 134702591025317) (lf 1135002771931103278) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523604055) (lf 972867689868099620) (lf 8523604055) (lf 8523604055)) (lf 3416479) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p23188 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79608181e486b70bdc1ad411d81fa0472076c0d901d9170e2d285c2860f0bc41834e2980ae38a272ec40b1da90e1e24883869c93015c7244e1b859e3972365c5a71cbd1aee02d8e1a86170bc418545f784fe09e411b431388e60bac7578312834b0cbc750412f88ea03ec737812e833f067c13881a488471a8c35086cb0d9217dc35d8007084614da774c06700ed39c60ad8e709dcf12e42674df5859637d231bc6530c6d088e111828a9ce303ec0d58e70872311cc1c84e4f880e393a750c0351cc6383c7504e6f9cde1282714c0ff046638a2772c3d9072514e607f85388cef1b4433b4ea185d2112c7504edd85d63b72181c2e906053b8e07d812e9dc30a9c1454ebb81f63ae40da8eba829f015c07f8233029d3b7e2398316800300040324edd86e60c62755c0fb1d553b6e23a8ebc9db3112c237849e8a73124c29c46a98c1e1aa424f4ed78d52183a76ac4ed1c9d3b2e02c8eca870f0bcc02c83870641394e1fd8e528c271b2430944c98322113c1a084c88d63137c31b86530d61193e36d864f04d53b4e25484429d7b03ec0ac8ebc9da311647614e1581fe3852767c6bf00ed3b362a6823a9d8b0c5c331c0770c2e19b2320c6630d960154762462f8c8218ba264c4b709913b2e2438e229d9310d421b80229d673acc3374eb988f20c5a1c8c3910c6d1b0e29e84428463012475c422f845e08c414546998d961a64212453b88fa0bac30683770cde14ec34386c2829b03fc0a64ec78d921aea762c66b1cf50c3622e830c9d8712e426945398452053229ac2e9005a0c0a186c2f10619061e0c3828a883b14e420e85349d8300b4753430d80760c3275fc0fb090204ba724c4891c913af60d4812c9d7719bc759812c9d730bac23e8371063137b600480171bd93ade004801301213ad670b866a9d671a1c31a4eb1887213ba757c4a11d5b399c3504eab835604b2754c4d108721472753c2e908a60d741814ea58c1e0e463298671062d0c561758314871f0e3c1e983909d4713d423384429d430d7c1814e9f85e237b2028c21500a1183623e8377063108f6343860c847708ec13b823c9d3b116c2c684b09d37116c2c784b080a303ec02846bf8c66185e35f86169d33003400480ba9d2f002405e405188ea0144097421189ea15ec2b0420d842209bc1064e1580b6385270ec2d31c39149e22e84aa81830f3c1e582cf0bb102fe0608013017d148603e808e89af149c215852089ab135c21484d48c7b1acc31e4e9588e61282092c46b02493a4e233851e9d230b2c11a4e8f8882008a746c07d01791aa632986a8821303e4017819302113a2e03e80949d13169c2d285ea8ac713d4291455f8abe10cc2b14e8781fe053e249814e9d0b0b1c71046dd84361b1e36e864d8d8e1932187c2f108d60c3a741c55d0ab608cc1c54e8184560e2a35bc6cb0d6d39fe0808181004539b60248e6c9cfb00542214e7b89020c5e17583169cf30bac02a83189cef09cc142819a9ceb03fc24784429ce7197c303462980ca18a436586088c8b1afc3224e71893e04b4737c65f0d41190636486409cdb0bac18b866980ca19a436486068cf31b1c33c44fb888616a427d83e29cd7120c25646cf856a0b622ffc6cf0bfe1a2c20946c58da615c4300c6010d8916be1f585ae86030ba41804e6985d60c4a733c6c90cd1399607c81088b5f16842d744f78b5213dc1f14e6388960cbc2504e6180fa024272fc40f05aa176a72ec5a7080e155c2ec4e5b81aa0aec05080e89c830ad47204e598532131c2d943c1882a0b741a3c6910d2619721a2c34507820d1a72bc2c90bb519fe1bc867f0c45170619d85ab081613842ed82790981025e2d285bf0b8213d423084428127024c00680969cab00ec18445f9800e17e42fb4e53882a172c728c2e10d111876363861c9c9f0b4c2ee4e4d88ba0c1a725c45f02d612ba724c0ff044e05b40a64e47889a0422711c2f31c45391616785d683c7078c1454e4383b608da720c29305b938fe01d80948bbb169c2ee4e3d85e20c3a71dc2f101fa00f40114e39886a109c1874e3788c60c1a71ac4df0d421ab636486ac974b2e945d183e2861711ac01e830a8ccf1a1c3334e338d9618a2711c381064101a606e806883f307e423484f90a49187e711861e9c6313640e046058c3e1814717c689082938b61a581c09c57169c0a7848f09261772714c4930299389e07f814e8107020c05d4e2580fa02ea711c6db0d1138860bf81c09c3f384c20a4e1d8b4e102c27685da9c3703fc24a814e8ccb1994308c6bf0c2138662d285c09c2f1b2c3314e15892a053233ec6db0cf918ee368863a9c2737ac34546818d261a0233fc6010cfd384614e8e028baf169c2eb4e0f8cc61b2c3514e0d8a0a0a5c2d846498c921b1c3694e0b82fe06f225ac485095512ce259842709693826245855c9c0f08fc13f81c49c0b0404081828a9c0705fc0d04def856637ba700cdf105b537fe08782a3033537f632b86478da2191a6fdc2f505ee0f8a6fcc35506f137de0fa8df29beb076c6f9c17f05460a2a6f8cdeb0cad37be0eb821a9bdb119c18646978c4e197e364862e8c07180c32f45f58bea1a5c212463f8db618fa6f5c6d10d9d37a632a86d98db6187a312c6df0d261892170c6db0db10b7e170825b05bd106606a83fd056e03a220bc419077a105a6f3c2b305bd) (q (ReplayFast.packedGroup 6 0x3994313865f1f9f3afc5d04fcd98560bcc652848105e23234018842d024205445a38fc9864e39b23a7c0db01ba03fc01182f105e610b47e48b7f191a3294018874f180a04840a8816b168e33241998fcb88e639b23a7c42d091e06343a78cc91f9605442574fcb85e2323422b803105e632945a383271f951d3e1798ca505e23234192874e9f933f243a44fcb80923d627e4c18f0eb11d2621682f305e21d240c8875306822fdc640812102d62cdc644832d0e9d1d265b1812102d22dba3a3c0db01ba1d243a380229f8f063c5b14eb981ba036c71d8b7300722c645ae83331d720d8c5c2846916de05a47e2c1ff023d3f0e1f58e010b653f06159821705b63efe32686589f7b040407f81ba9f7702bc05a80229f730eec1c74fb7827605d27dac18503813ece289851b08853ec61fd85b51ca2104a2dac2bd0b693ebe0758fad8c3e104a7d5c2e11b4a13641a84ee5880a3b941a8491387f60ff44894fa9855a16fa1b4c355073a0da27cbc3f31f2d3e9e27681be8387151420385d8837f070c13c81be9f4b151472e4fa3826608ea7d0c2d30bb52afe2828507157d3e7e24981489f270fac34346d39f261b4a6d2c2c30806172a6d1cda30b6e36927cec295020e07ca7cdc46502413d562308f5509a53ac62198eb09f33119408f4f6d8a8e17622dac3fb1ed90fc626383f10b693e5e1568e188d230fc4348437986aa0e6c1bc4f958a2e16fa7c9c67906d13e4619e80689f1f17f43414f7f87fe3dfa7c6c2b90b913e2e14b85090b611a0634083789f1305fc27682d303813e1e08781709edf100c7b742d985b237c42d946c78d8e1722324c2970c9216c27c2c64d0c453e0e24781489f030b842e54d8b82aa362a7bfc52d0b913df608782089ef7141c2b844f789ee148a324c64903dd3de61078f7784fe06727bac3ef0a0616c27b9c5330b913dc6052821a9edf0af47b6c52f0b911a0634086de9ed711a408f4f698336060c2674f67807639c208ec03902393d9604c852904713d8e09981ba9ec3091c12484b29ebf117c08f4f5d88ae3c827adc48102593b86291851d03b63b827acc6291e413d5e01586291e953b561b18ed49eab10e42914f039e06042a7a9c06702563d4603980a70bf13c5601483311e293ce601c8f389e9f015c113814c9e9b00e4234820502453d2e2268f20885310e421485229e93009c02180649e8f01f40fe80949e8b0e043684f438d4e08f4032437d8d5201921bdc34906fa0dec1f14f41836a3c2279fc1fd011d3a7e01d8e9e9e7b00b47364eab88f63aaa79dc59907753ce60b7845f1e6f07f40914f3588f61a72799c45b0b1212aa796c47b004e3cb2798c0271cd93cbe0ed82389e5b06d40328f2b9ce604b2794c59909653c9e2438f258b3212c2791c49502953af60268ebc9e4300bc0c68e649e3f0dbc18d4f1d83b60b2c11c4f1b87960e3278cc2a31c053c5e22f81209e2b0d7c1814f13890612aa788c14d0296048c6fa81209e1f09e40d04f0d88d60482785c40507113c2623a815d02593c1e2408055035638aa782c2cd04713c0e0f380929dbb014c76e4f0181ca03da77fc2c505c939ee20985fb0d15198e0278e7b035a198a77ec49302951a9629b86850d49128e70784a29df710340764ef99c1e126a77bc09b0bf11996227806700620644036866506013bd623a815b0d7d3bce2418ef188b212b2777c2cf05153bb623184ce9dd7399c72f469b89721a6a76dc26f04693b5622983028d83112c3604ecf881a0b340764ebf835204b2706c4810352383275ec0670d7f06a435f4eb58d421272756c4850b0a12c218bc3171d5a128a252ceb50631128e252841b09453aee20780ec97fb2fec5fe83e29c0f0b2c7034eb99d5e112c01a86a31c2e0c0a759c04d035211d40964eaf8896127a754c56909393a8e7598e6e9d07013c7234e2b9c56397a738c4631c7939662c1858d09fe110a723ce5f090206a471546bf80ee1afc0964e2b8ce218dc0964e0d9d9e04c236dc5930a4d1b4624a83208d93124c74146c188ea39c2359c4791d7514ee029853a8d5f03fc715469f80863b6a34ec0471d791a6e1788ea28c1b0bac306469381f2391a348c5a11cb1039e06a80e681d7035407545b58b4216d2086c0f90219042e07c810a85ff0ba417f430585d20c12074c0d501d104c607d8130825703ec095431985d60c62096c0fb025917262d185c88b8f168c2e346878b4238322d8c5a10b610c6e175831a8b6716842d945cb8b46172a33dc6930d21194e349867a8c1f194c30745fd8d0e17f2337c6870cdd19ce35986728c731acc31c45fb8da217ea135c6d104d519d6368867487931b6c1e4464b8db6192a342c6af0d8117ce36485f2884b1a7c21246838d3a1092328c69b08490f2634183c88bf71a141e4426b8ca209aa003c5fb000d17ce2f980068bfb17f40034ea18b6e11847544e7b809e3ae2737c0551d7d08c61958230824b03f4092410988a2042272fc0551cf539561788e549caf169c72b4e3785e238da726c2f11c99388e02c8e229c971224725408581b6021227fc5a909fd062608081888bab169c2ea45d98b4e17622edc5a70bb5052e07f814a829303fc0a440e381ae038a091c0fd0245047e07e811e824303f4090414781fe051a184c2f1061113062d584c08b7f16942df45bd8b4a16f2190c2f30641) (ReplayFast.packedGroup 6 0x3ca45a1466788a204140c88109021a05447e7816103d62ccc2478b431d362d3a0e8c45b0b1a12aa036c1d300da07441a58b7483a301b40e986eb004a2d6c3338b7b09061b6c0e8832706562dcc5bc85270b262e220e8c0250cce2dec02480650c12181c70b8e330cbe07443a8816b16ce120475f41d196c611440e84751804a036c06e8e3b00722dcc5ae844f1e2a3b545bc8e9d17091b6e5bd8273050a06840a8815902be2d9c5b18b6f029a117c08f8643848a12b20e8ce471cca2d8a036c1d30dd600941398285034201b40e88643173a199e024844702ca0cb4239837c8c87064401280670c86199c644803d1806057c08486a98c5618440354667864e1992321c44702ca0cb423986a91e910746012834b032232840b286670c62190c0e881a70db600ec5de8b9b1d663084062848f1c4e2f741138c648db71d446404667888e0f8406d83d707a20f7406e8e171c6604245fe8e3b19020d041998300860b39cc7a4406d929e057c2288f210c5a08f40e986eb004a0d2c0368f591e9201245cd406d80da057c2288f210c4e197c2418305064e0cac3338c850a4e33142ca8c688ccf01240af84830cce3ca42cc816d0a4e30742408ebf172d199e63e86db18c10c161e882730b86057c2288f210c5a199c0c88025050a06846568953060a26862c98cb2860b149c6408341060a26fc28189c092a732b40828273050232741988c810076083c5de81eb06c22682036c15f08a23c84315861109060644012845b12a601b403384ab0b1e2e4a4a9ce4d0682120c7998c98929f074c0c88273050a068406d80dd179e253c4a98e3b02de2ebc41dc0d710752ebe1a08c6092a70644139828503420f440b889530b8630345d783411c9a2fda5d7c9c1182216544df85031375254e22d858f1e25253e5e7819104e60a140d0894f1f9e254a4a7c1910dd609cc14281a101b6037471d803908be253c7e2895302b230745d78c3106820d8c4dd494f832230646308159129d2f3e5e7816b1dad2f3e7258bce8ccb0d043324bcf97e639245e78f2901922ffa5c6c28107ba14e45c646ab8d56199c1804b8d9f8a13fa0e9c28504f607040e9474f9c66190a358cb37007a2ca2317c2271d31074e3758273050a06843588e470e9e074c5948c75171a18bc5f54b8d8d62074c63a8b2904e60a140d086eb0e9e391c01289531d72389c5c68ed782da2fca5d6c3fd1f5d2e360128b2902f6300c1138bcf008a2e340328333018a2fdc01d8bac971b182c3228bc917193ae6236849509122fec6018049088e0cb41be4c75965205447e781650296122460141d38d62074c0a88fcf02be05840a584891685074e63a86b11c8e0424315864503a60b5c757c0d701b203da63ac273050a068437586b10e9e391c0128b63163211440af8e650c4e197c63a8eaf16ce011c7554eaf96c61144012815f1cca38cc3518eaf16f605b45b74eaf88de127c199832d066a2dcc5ba8b7900763d145ae80c516c131d613982850342254a5e4c1ad03a11d3e7238c0916961d3c06b815f1049253e1a0894e8e9f2e0c0a881090c5618443a7803b16962f2406d80d701b2031463a8be701761dce12380f68e9f2e0c01280d919220d044ca88cf07c20f5c1e883dd00da01bc5d246b184e60a140d080db01ae037471d86b119222e0c1a0819110751d1e244814a8d63037406d8e3b0dd609cc14281a1096e1d1c3a78b190d622d9c0a5846d09122dec0b28eb88d630564358474f83221d3c3a8c34113791d3e0c88b370e9e30740a5849509123204644832d02ca25323a7c1ab02b225223a3c0dd01b638ec0a8874703221d3c59b8751183a18be0d5847b008e0744317812c8ea3037406d8e3b02d231823a7c19101ae1d261a0883a8e8f054425b8b190d622d9c0b58b7b08de3ae2358c1ab08f6011c358812c8dd709cc14281a101b609ec06e87470ea203f40828e3b1fa61d3c0118fc70dd606443a48b8316ce06f40d587728dd70bcc14280d704f62dfc66e8c8d194a3abc0de8c2b03561baa757c479006205440b58b4719920c9c02480651dae3aba7e3c273050a06847e3475184e60a140d087511c8e3f1e06d80dd1fb1391e7238fc716fd391e0c6819118091ebe3d781ad035230ba3d7c3e107ae0f441ee8b8f03562e923a8c273050a0684627875116d51d1e139828503421d1c6278b6b0e9e1d465f7819301b603743a88341187e0bc47e880228e9f2dac62780db01ba03f471d8023187e0bcc1a08c430f5e0c9c597474784e60a140d080db04f603743a78fcd03763f5c7ed80fd1c76008c179874716ce2d6c5b98b75009a391c1938b188e8f06447ef87469fb709ec139828503421d3c0dd8fcd01b603747ee81911fb61d1c01182f11fbf1d441a08c1d03522e5a7eecb6716b62d8c0d4818f0e8d3f6e139828503423f340c887569faf1d3c06d80dd1fae06447ecc7590eae008a7e9c0db01ba3f4a7ebc15116ce054c0ad8b631e2e2dea7eace7300c93f4e09080fd085a008a3a9c2b705b51d4606d80dd0ea21d4c0114fcf9f9e054c0af8b2a9f9f2fac0ac8b289f9b09cc14281a10e9e036c06e8fcd00463f3c6468fd1885e38f27e7cc2b01fa30140a98b7f1eba189c32f8fcf069632927e7c48100aa3f3a7e6c273050a06843a78c2b16fe0bc41798c8d194a00c424080551f9a30140c6845702a6))) (q (ReplayFast.packedGroup 6 0x89a3a7cb3b064a2cda27ac83b0186017c446888f066a0ccc196874f16f22dcc5ba8f6709e91d3e3a78e371921252e0f5894a8e9f059471b8bf7172e06347a5874f1791224671b8c80911f22340618b1916962ca40c681611e9618ac3228bc91639223641d80c3050a09ec4468b4b163a07040d680d710ad223606e80db1c76030c1998c91050a035c13d81c1172e06b442b483b81ae224227acb5d018a13d45b0466380ce198a337c36f017918be0b08f4a8ac712e423184d2844f0d2c64041d380920c62097c0db01ae00e40484113897239d2061cc3b0186044c625805f01b603640e980bd0176084c113822b182a316441d866f0c5e158c2b6812e90770f741ca83d707120bcc62c856d01b6037441d802301fa2fbc2268157025f04bc0238b2e90770cbc37dce71187d074e0e980c28cdf0cd4597462f82ba2cba0e9c1d317a91636238856d0941074e0648b2e8187044c62581d301862cbc0b1815d17de30ec60a803917660364317858c8187044c625866f01862cbc1998307187d13d606d80d9070202f2061c1131896074c2b1866f004a311c02f8b2f0186019427a8c3a8ac7112c2268c3f007a2fba27ac6091c66385c01286fb18b2161c2b18c3f107600e45d98ed518aa13d40ff85229077009406b8bef1e0600fa2b1c025007a00ec5f78bb30216079c0f5856318a91bee11e86a708e212842b3856918aa31742db828504e63a8426b81170335030e06d80d90092011c0228c43182a2f541c080c3044e30ea337c1d3004a311c0898c4b00be1114213846308ca30fc337803f18962cbc1998bef01ae1bec3168f028df708f40328049008a310c7118bd48cdf2fbc0b18b2e83a7036c06e866f004610b40e9443f82a2058c61d8f3717dd074e623805f1ce230fc06e80db0cde008c0e9843f18aa035c3a88bb306c61bea3a8c0db01ae0242337c05f1ce230fc0898c4b0cde0ccc597466f989603f45f780ff182a055c0ba8742887f10fc2c88c3a887f223428e41d381b6037421f8e8e8227037406d81130ea2008c21d811f00be116414282730cde074c0cd84d283a720ec0e984ac907730ec62382f318860bc461f83d707ba163c2c28c5518b20e241ae83710fa51d46089811f00be03f41398285033610f422c83d109a212ac3a885bf0b1e30ea3a8c5951875047e06d80dd1d91044e02f8459050a09cc0898151165e047c62384510862134c0cd80390ea11ac619886090c0e385c7338ec1046231542bc8c58823f044c0a88f291875044e0898c3f0d62311c597833100be2dac1428273023e00e40cd883b0c12385c7608c5509aa22362db8c5c90773d245c8411f8d62047a3a8c0cb17651ac60898c3f004a1ac4236848718863f245974749808a0192358c05f0cdf1ac4180c4590955044e02f8459007a00ec5f78b2f1766044c180866f0d6212aa375c4b91cb212aa337cbb3165e03642368489090e30546218047018a2f54321836f1d32084c73786350cde0c6a321c0db01b202f2228c459095d044e0a8815518763054724848917aa3c940638c4680bf1bac02f8113187e00f45f78b2f060211440a8816302aa312c61d8c1508ba1664293c48909611146139828503421bac02f8c4f16d6044c61f8301007a00ec5d980250a4e312c5f781090c5a08f459784510c86310c024832d00c9190e711858c88a3312c5f781091c661a8c313865f0326114459783d704f611b4321832d18860d2c24a8491182a05d462c85dd008e3b8c4aa852f0939190e5f78193165e036c06c894d018a3edc05d8bd48a4f00f45f78c4f16d60424313865f00762ecc59780d90c86149c6218489182a39bc06282131d322f52293c5270d63164c62e46439d9616360628bd4860300ec08fcbb3023e2cba089c05f16d6313c3758273050a068422783410b1a064c5f78039165e2ecc089811f8196311a089c03917662cbc01280d70226190c18086610cbe1ac408f846918aa0d8c44a46b180722ecc59780db01b205440628bd518763a6405e816904260e0460a8e6f1885190e1998c4b1ebe074e0b78c3a82272cbc01c82730502044c08d864306660c9c6258c43090e3c9c0e9820a8c87035c446458d80be2dac627834104e60a140d0883a83a70cc474e8c4680db035c049405f80da2d1c0368273050a068437581d3191a00945bf805f180a00e42c68cc9066605945e38ba11e92032c303823d1976197c3538eb318563b6466e8643069639b4652464388e211cc6718ca506fe1b422c6cbc7191a017c60286430b1a0c9c1988ca51976121c71180c517c9190e22f815102b2047c6158c710912190c0a6458d991a017c602845f178e1ac430486071c2e399c76a8ce10b1a329472f8c2b02d63f14638458d88be121c3a4858d096205bc6384749978e323406b8cbb06be223a358c0cb018a019465d8be500923b2c652405f82be3d74316823d00be3294024832700c9017e0af8f5d0c5a08f4313861300be3d245d0405f80be0d2c66e8ba10ccf019c0d6807683a7009401e803b1c8e30145a38bc702be032c65d80c517ca074c66486930c4e197c06d80d91d3202f463882130702089c6528e6f1855074e0628be501ae036474c8c711ec203da036c06d04e60a140d08b190322035c3a486eb03a601b458c8191004a1ac459b803b1642199c58e80670d511b6e0a881611666) (q (ReplayFast.packedGroup 6 0xe2c58c8b2f050a09cc18d81a7035a2d2c2b181a1168e06444dc83b11389158e012805716322cbc14282730cde1fb45a1816b03362ca40c685628fdb015c592837300820ca418a866b1c6618bc594877382d22cca337c48f097213bc02b8b2506e6010400b828107ba3e0c33783150cd638cc0638b2100ea2d0c3178b2908ca3d3473a855109fd01d625c848f04f60a0422c80751de639d42a082388cdf0ca43f6431b804a0d845958057164a0dcc1ca83d707ba0c441c58b1900ce01043378135027e050c3b980770c2e19b418d84730fdb11445a1477386e62c64597828504e603640d08b47032226ac05088d08d2f06347cd8b288ac7158c59b8323164a0dcc1ca83d707ba0c441c589b88cdf035c1ca83d707ba0c44012805707162c941b9885286c32cbc0128009050a035c13d8127035206ec33781511f9e056c5a18b3308be3ce40918b2103fe2d3c1b088508cdf009459784811632019c02086be8cd315141c4466781b6035c014862d1e7e2d72026c04d0d7d19165bd818d1805089e1138b728a730f841eb83d107ba2dd40c68bfc844f06345fb411f84e60f4425584af023e05c2061c50f09fd01d607f816d007d010e0b68b32807f116414083dd09723bcc221858f0b0a13fa012c227018601d40128b7b199a2d0c29c803f0c8a309c0ac80471d5618cc30b80428c8b0bcc66680db01ba03fc011803b00723224601815f1eba189c3098043973a010c333403f8a72089c0128b4301862dec03a8ccd050a036c13980d704f6037406c81c1173a06b4322803f1c76066c601818d129205d40bd87730d7500fe0618227004a2d0c29c828500ea09ec0e0864516f62e7466682f301b603743378669184e03fc011803f02d231b2334c067008619a2337c0c3044e00945a18539050a01d413d81c10c8a2dec5ce8067199a010c7918c270cd311ec35f464582a205647918c268a73089c01285391941190e06d80d700723cfa29cc227004a2d0c03a8ccd16f6030c29c8c89064e198c5ce45399c6e017a012c07507c20f5c012848706a10096142807504e600940cd805f08b214e4036460b96ce30bc6108663171d14e607e80db01ba0bcc0118111095d10f6013802d16e501b61f083d706a1009602f845904e60f4426984d5086200942df806d0b2a12aa036c05f09aa116403a80c3050a035c13d806d0c1606f43d7885680db09cc14080250412017c32180dd01b61164269843b087a008c036803e88ff07445b78c6518c22fcc02484571eb107460af8bf2804b017c26a85b701ba036c22c84d3087610f401180250862190c06b84af095607440a885790a2e11fc3058093007d11fe02f86430a7201d4061866919ce30bc5d1847f0c8919a661b847b174e1916021869d0c8a18d4033823d16f22dcc19880648c8b010c35f464388b20c1a29cc0c300ea017c58c84d5166e2d2c22c828504f614e43058b2b037a06ac599816f1f8a3ce45a78b2106c6280a305c273050212240b584ad1ebe3f4c0a685170072091410545399696116413983d10c8619143058b290c86063459983d707ba05b429c8f4f1e522d4c592838d167e0dd44a84645965206345a5828501ae09ec59581bd035620ca321cb2908da12242438b2b1f9e2cec0d580551eba1a5c096460b82a22ccc256811f8b2a163c2df407580ea182c08f462d8056009c5b1460b9da2017a27ac15f1eb9047e02f80750ac6089c0618b7b1686322408f84f518063d74316823d0c163d245ce460b864e182a27ac4651d85047e25c815102b2057c6138c0318da03fc24784651fa62e34008844280eb017c11380c3050a09cc0c5819b08ca13d43f6883b16f6047c65b807502a205646138c6d091e3d3c0648be080eb062c23284f5023e037406d8e3b19120ba4013864306963284024807500ca069c30386131dd22e72321ccb719aa073c305c34b1941073e02486690461047e01380dd01b638ec644834b194201240e7846d023e123c01c8c2717860564062806517c2181c3218e6706de074a0e7c34b1942012401381cf19aa11f4305815102b2309c0a58b9d034e019c762460b88fa012406d80d900ca181c733860d03a619bc5f041cf86963284174888f0c16073c16b8cd90b9a17ba305c15102b2309c29c8c6c839f0124013806500ea182c0d38645039d01d6013804900ca181c3098e670c122e7473683151cbe019c03a8421184e17e40a780a917c1223e2c38c6c9077120c02f84b904e60a140cd83d704f620ec451894f0bb2223a4a7c48304e60a140cd805f0972253c447ce4b111d253e02f8273050a066c23284b90bbe133a451c48308ca12aa447c28504f606ec277483b8906017c139828503361194255805f097209cc142819b08ca0f442be85790b7e133a3f6c22700be09cc142819b08ca037406d8e3b01fa2cdc5a18483069620ec59f87ed004600e40888b21095a0d7c4478b3f1676035c1eb83dd16a60e241b888a28fdb0d2c41d8b3f1676120c23283d707ba2234256888f16a60e241b887ec911f1614599488d82de2cca41dc48310760c0227ac0dd01b638ec1a584f516762cdc5a18323090612ac59f883b8b262d5a27ac4f5064e0cc46508c9d0906268425544f5990232241958483095632142c98c98844f017c14280db04e6037441d84f5044e38ec0cd8562844f0d2c3a78333065a) (ReplayFast.packedGroup 6 0x335434d8cd083a30094004814919420ccc4484149865a0c9c7388c88825b00fc06b882e813b009402d809d02ea09ec14281bb0082002401f805f069639c40968c2717d630545b38149183904b60128041025a314c6668c09170632440a4c3331ead04b63168e77004a01040958635047a01940a481b5129204b411383330c8904b66258333187d04ae23d8eab025a06d45c8409d804a016c02c8041001200fc04e817906960c2c0958c53187e30545c88c4b16d60ccc796412b807e04ac0e88ba3173a2e3c3608b9683a303e4303823d0cbe1a9c0e8869f1e6a33320e8cc27185e3b6460e412b861604ac1998bdb0c8603145dc4149973a0ccc5cb412b97c2190c09540f980ca3d24333409d813a312c5b580251722016c60a8041007e03e4796834b18a503e6199830b187d029e70f85b2813b009402d803f013a0d2c3d7409d84f60094142805b0376035c413403f80be00fc02180f9004a016c02183e107ae0d4401f815101f2123c04e8f4f014e05940af8be1180611940128009024607f4095c0c51785029e01f8bd51896058c5f78465004a002421f80c5176502766368165187500fe0a880430256029c242803f08b212b42c1809c8257029c0a884591d59029e053803f82a2010c012805703a200fc012805900d904963058c14814f029c092815109650496021848903a2165427840a7814e0544012800908b2048c0218125025600fc256824509e20a1413d81c1029104960a88459014e00940048123002e010c07e828504f60a041ee8239024a07440a481c10972110c28884fe83a330640ac8c3a824b054477840a782a2029c2448125166604ac5ab4125814e05440928bef03a21224608812b88b202a2092c48908b205440af8c3b18ba02a62ca84ac814f3f3c60a8bef02aa2cba04ecbd7019231a202fcba1014e30ac04e841b191a017c004828504e609ec14080a917ca01645a38ca5065a33241868ded178e33840928c050346083c0f58c4f037606a47238990824b0c341428273024a06847864125850a09cc140816f0342082c09240a9968e017c00480c50ea22f1a053c09d0836323402f805b00ae32945a38be5065a04ac664409d8836323402f804100120a1413980d9061e2d1c053805b00ae2e846528be505d6313c0d08b7f004e3d2403386090c0e399c182813901521c8c47c809d0bf10c164a68f0d1c8d02a61758041015217e42108e6c815302a418a40a7974230ac5a3830f00be029c5f28059194a12046278b7f060a1a72053cc2b168e0c3c02f8041189e2dfc0d480271e92019c0538606861f2d1c187841f19910c3e20d8c8d00be00240b1830f1809107e02f800902a20a141398c4f0342057c78b8c048837017c627862f00ae2d1c5f2841b02ca057c6648c05083e31c220dc05f0c5e2d1c0168c4f00b63294314804100ca1824719863d083611cc6648e4b180a391c732463d80be18bc02d8ca50c523cf45a3462f989e18a402f804118562d1c01681590c7a3294240862e8c7b313c6158b4702b200b4314805f008201645d08be50352019430380a700ce2dfa317cba11faa1a72314cb4706660c9c01683311992329465d8629180a115c02f8017001218546158c0502aa01645f28ba10082313c0d48b7f00ce3c8405386268c53117c638816f1e4d0c1e23383068c2b036c06e80ff00b6008a2f9c457006e18a4732412b861a04aa20fcf39025703145e340a781f6184c32f812d025601cc20f80a70be5158e20180ea8a77111c0ae849e89e331740ac8c3686e737a416d436180b63c8a18dc63d0cb503e607c8c1502ca309a07cc15902ba312a03dc4031ede189472d403f802a005c241803e8087010c58e407588b2005400b828107ba120c375404396322cbc012804100ce010c59d805b165601d477a8b4280eb2cbc01280431676016c02c827b050a06ec59581a900ea2ccc5928b19001209cc07c856308b201ec0cd8f271e722cfc0638b2080f73c5c03d40f980ea2cbc01280431676016c59581a904f60a140dd8b19001209cc0d08b471e2e064403dcfcf129101d6597802500862cec02d8b2b035209ec14281bb163209cc03a81a1168e06444cc407580f601d422c80431676121c597802500b62cac0d48059164a09ec14281bb04e612ac599816f0b0a092c0cd8b53042a264a03dc075165e2c640c6888d165101d60a8802500862cec597805b16562c640338041168611d435f404380ea0d841758b1900ce1dcc0128057164a2c64597804100122ca4336802f01f201ec2f986270c5e010c5a14075965e0c6c59f8b19050a09cc06b807503362ca40c686db104901d61b08b2f06e606b45a581a71f0601d45a18213091e009402b8b2506362cfc1888b19002e185459b874f0cca2d1c25c846509de39d42e284f10aa214ec5a94075804a015c0048017050a09cc78b80750341185658c8b2f004a0024142827301ae0a047388eb71bda06845a38b21169e06447868b29041e1b6c4a54373804a2c641b983608ac7062c34b437380ae2c9417580670082002403b861506e6158c2fc807b0cdb1d445904563805e00c4594830b166d0dce188842101f23b14594830b1c961d3c5a1436186222c640338b2f004a010406c8b2b00ba06a42408e0d00ee084c30b80bf0cda3c7a18dc02506c22cac02b8b2506e60e541eb83dd0622)))) (q (q (ReplayFast.packedGroup 6 0x177259fc4ad1cd612142eb421d8816087c10e85da967710041618607015618920fbc1f705152cde1518117011a081a599c1db0a8e08da597c48b1d621572595cf831f3e175a594c47f076d2c961688df296430e746fc4af98142086a1dac3b5075a2be258ec4031cb52c6602b8ee49373076c4a58df50b5226e2501c2b305b520ce20782d51065278e14985b0938b155c2ee49bf824e06fa4dcc1db1bea0b2c2d58140934309e42ee49938a523972370c6c30dc10d1617c83449323184c312c62501d125563098f6501d1254e08181dc92a338c46d2494f8b56060c145494b8546046428c82089293151c41340c18182038a366c40b0bb50c3e2618501061d13d636684f491f314042d848a380ae052a448c39d15f1223e045808d004522361e580e290a714042b84851856e0dcc21e483b854609fc0fb819a90671abc02b80ec904f102c2ec482587ca37ea3f6c27f04e208223d7ca67014623fa0efc1df09fd1dce104820b007204823b6c5451c9d130619d84c083bb077401145518aaa15423b5c2b7056623fa3b4c2b50566279a3a8c1df05151d3e21584270ac11d061458e050306110a36dc2a30db51c8e1b98e5a8df705fc15180271bee066a375c117033d1b6e0ce81f505151b4620782d50bb913a627484428aa3154422146cd8a8e3972361c60305b51b06166828a8d7f04540bd46b389b206da0a0c4430a82050411b454b83b619ba2a0c5410a96110a358c1db1e091a7e087817a8d37057c7ac46978b46394a096c325025903e619a80f880eb162c03a453b88ea14ea33fc2931f85106e1fc841a81bb11bc06e4073889201ca021c455008519be1518f7c8cdb011c7a046138806184a303c2bd0c0d0c561538314843f102c10f466788d23f12331c3ef1f150fc61988ec0806b00d476a429985320fc2322c15b1d651836029860c89bf12dc26f4605881a181230ac2f30c29190e1f98fa88c7b016c368462f85861b6417084030c2603a42948099071918b61f484148c53100c36686d70db20b8430180eb1b4a06b4720461385861722305c1331d21181e1ff8f728c0b0b44076455f87f6104a29ccfa509eb17c470e44f18546035c6fa83cf01c512d6050841888ff02dc767443f8cfe03a221ec401014603a2210c413083f39442e4441b872e37e21f0c2cb1ec50f7620782d50bb10c5628b85bc861f0a8c7bb8208860b0a8c128810f1eee3df2113c2931ee9087e27385430ba90876270844283a7181407541cf8a861b0a0a4c2d51d7504b6239802d089604b474a83af074a1294181412d805a1a8c3508e171cce0c0c095c39d03a5049610f82630439047e0238f0881f3112c760856f1df10376223849a813b0dfc2af40758b6e179a039c4710ad21282021c1eb0215009e013804280db08e435d405f80aa03e201fc0550d6500a601b84571cc9009e02f809d005201b404e802705e604b430a805f1ce2116424384ab095e00fc039816f1cee047c26a407398d20cc4630403f84e609ec2c9859905ca3aba013c075025a017c04e8459007e0a1406d827b01ba089c01382f3090e18540dd84ab06961ebc3b580230082016413d828503761ebc3b4876d0502019430486070cbe184c039812b16ce2e3c5e88c37039e165411a89e280e70f841eb83d107ba2e0c6178ba51ea62f9a013c3d7004e0f441f083dd00be02740968e7119022dd403a8227007e009402080650c1238cc27a8bfd0c0e184c32f82e9050a09ec5cd802900ce32a40e0812b035a3084039816b00ae1d0477b8bdc805305240124027813a049401380290c5a2d7479c8b6e844f39c421e41d1802e39f20e7c0671ea1049602f809d004a0524024803f00ca181c32f8075025a116473881250912392c18884af02da11fa092c311024a1ebc7ad4149802a005c22c828504f612e42418443095e12ac0a484ef026a06ea0a4c3d704f60a041ee853d0bb23ccc27f407580be04b40a48c4303a202747388c3f08b200fc03a8c47005a012403281cf0d6212d462c407587c20f5c012807506a1074619386fa829304b402f814903a2311c19886fa83a300945c882f3025a185460a8047013a00fc02f807518a604ac0da86330c2e3ba45b54149804a2e44179812d0c2a3054023809d007e017c0a48c4700ea314c7968b6a8293009402c80c917a904b6004802481f31204715409d813a00940208017007e017c096846501f232846218b9b16ea019c0a48f490c0e197c3098eb3184201dc0d381ad195212e42478e7509723ac426784b9002a005c13983d103a2089c04b41d187ae09ec14083dd09fe16dc2ec414986660c2c64040f9804a0104004803f02920cb42398f3108e60cb401f8b5b1d4a03e45b74149804a0104004803f00be312c5bd8b9d004e052403286070cbe07445f08057184e120434e41d180be312c5ce8b7b004a00240a48663199a12e4020803f004e01943038e67025a119404e8015002e09cc1e880990c1a017466a848f03a2069c11380971dcd089e25c85cd09dd074602f80090292010401f802700ca181c3098ee8825b02740128041007e017c31681d100ca1824719812d1942310c29c869317f504b6096803f0c5a017c04e81d11f9600940ba813d00ae010401f862d00be02740e880650c0e399c3048e33002a312c6018b7b173a2f847ae8f590cc618346448455199a) (q (ReplayFast.packedGroup 6 0x1b760eb86dc97af2f5c16f4dcd87f60a4c15c8dc19b5e10526d9c2930abe36be36186949b5b1b144f14c918a2e32426d5c2db18d331a432e45d785a6175a6bfc28f05b5351e2f08e1a87430fe41d084128da7198c28486d29a7b0b042104ce199c20ccc1968daa966709145994c4f85a23882096c049025909ce1558c4e808700cc0214027850a009c26182730341029e1f580a69a730ec41d58a7a8c530ad43144c8d87f635fc2094c8185723202644c3a71a72351c0d58d3c874f32346448d88872f0e7c3da83970f650e7e1cf83a70fa536861fd83fd07f224da6ccc2b70879364613f81a0896333142584c6d880a0e2a1e9c3d318d9187e30f84149b1712542214d0585861a5a681cd09064a342a670cdad064e36ba656cce11b410c26656830899cf338c68a8ce71a4934066828d01064a340a648c2a70b851b7e64886de883f107c20a4d7f9f021a226bec27704da08226b9c3fb05720f026a7c417068e0b7a68ec3f30b85341e15c869699f733ec61e46c181b21b0267dcb3502ca31ba671cce31ba60c9c6ee4cf799c63454673c3251a39338e19683331b9927ee1f483e71509254e1f483e713f51f8e1f583e70fc50216152888f12a60212670cd0d02ca370255bc45b08be0822363c3ab156d08863638220915b0eac4564a9387560e8c5494af387560e8c57946538ca6197266ec3e907ce2252656c03d19591f161f483e70f8933661538fb30b8510861fd842099ab0a944a9820b041203f4447414f829e0e22668c2bf196d331607e8cc4999b38f400784428e830a8c3a04cc98cae37ac4f148ab87d60f9c4554cc581fe05c265dc2bf13dd26d61a089b48c3f187c0744cb787fa3eb40744cb38b4e076c7774cad854600ec7bc4ca9803e003c0484ca587660eac1d88abc99430fac1f489208ebb0a44149875c993b0fac4f14c9987d60fa454741dd854a035c70281dd0515324633d8414991b06b40d48d98991306d46d94c858866109c28e492987660eac4944c75856a31d247cc8f90415320614882da98fb089c1498e0095330ff415b81d284330acc10c473b87660eac54c47158e4e1c54348873a98eb0acc46c4c7187d60fa4569c3e715a502160718023079a0212636c3d906a131a633d841695e30e8c1d983ab15e115ce1d9857298cb368467f80cb1a9d2a8e1d183b315452546170817f05962542630c3cd09fd039e15f80d501cd317623084d297cf015c1c5492f81ea22d20d7c3a501462e5c21e40e78db2192c32780e7035e085a14fc29f17cd1ebe49787ae98b311a428f43e184960f82292c4690a4931561dc8db498a7040c00f8015017a08fa627c4cd0a2a16f2055c2bb0155312e2308524988f37c4367408380ae020a621c0e31e9a066a5eac2cb17a930fe4c38107139d30ee7b58f990b79033615e8403014203340744bf7858a2fda61bc1b51b2107be14781ee986300e40cd405d816a0c7c02e42dd851e0b72617c2930b6513ee24884fa985702241b44af982fa0a54135499183ae2be211bc3c51cb507a616581330586100c3058991046d065631d826b03d206525d9cb0d1766273a613ca031f7e0492610c2ab0a1e16fa60ec2ab0515306623284ce982b0b3c2058c1109c2177227cc4f90a3d304620584430aa2139c2ee4bb985862ee2606c1330596382a2e5c2b90b9530260eb8fc0980b0b447de4c0385c225425ffc50907de02243244bfd851e2fca5fdc5e517ef092417246dd814a1b725ebcbd70ca92fce15c82da97df19541708f7e9603028c067440188022c024e2c2cf13892fae1628be7848e0b925f2c48708852f860998e0697bb0b3c2a385e30bb125261678948904f0b3c2a385e3104d0f8609985f707c12f6e2f18e1c8dbb0af429986dd0c0d2f5e36c856297ab0b844aa827f12a1086e32b8a02815702ac200821b1f0a03a25e8c45b0a3d2f3e148819489d3138c2744bc989760d423b9c2a70ee6170a5e3ce6102412f0e105803904112ef6104811509a52ae620182c301d1158e1618562876b0ed455c83af15892ee616d8de916392ece2638ade925f0294050892e8dc3021c07144d189b206fa106c46109a1046e046811b0419158624985608b971b842e54baf830a3e425d3c4070bb904861038b91024113ae0ed85190a2205020c3c5ab030d02ce27284eb088502b605980ad00452e9610480391cc11d462d48750974707040dd848f02992bb61d78aec9743145c2ef8642973b14c47b8435986b20f8a5cdc29105b91ace09386b2972f188c3e5c61d019d1f263e487cb0045255620182c30db20b844aa4b93859e3db25c8c20708d2082a5c7c52907252e361dd8dc28d83076c3604773841211943b940cd8c4618740664365875a0be41b28b89878e0d0a5c2c40901d92e0e2a3823896ff02640674b4389062d0a5bdc53106aa10fe200843e96c713845b1416382c635f46c58d0496e70d641c9416396e605740b18d7296f30a8c10280e296eb169415186db033a0f440ff85c2969f341c6c881551afd07d615181f5169d2dce67b815719f52dbe04c860496d7123c2774b678816176c2ec84e10aa12d8e2738fb296c30a8c28d84cd0b792646294809913212d7603d8aa896b70d5c29f851103bd189616184030c4a36925abc3bb16a70be46eb4b4f832e0a2a4aec15912b92d2e1708606968f0f7c1a84b43890a) (ReplayFast.packedGroup 6 0x2c7c23a834b169a12dc0da807916aa316411a805e80f303ec2798215084a18dc098404b88d2119413a83cf009600e45a48b511646038c58d836306822252025c42706420d2c2348465089603f45a08b4916a22d34711837f08de2c9c5aa84f3163e012c25b82f3163e0ba414383df163601a4018834100ce008c3e680791f1d001603b8005168901de07e845f17c9001619882e9007a32e46378c4919a6114c036800517c6316466b8e1518520854143827d0696333c0e28b9f036a018c4ab400598b209f41418213047e18f41a5836f199e03f42928465199612dc62c8cd708ee2e7c01e8361034e2f8c0228c4919a613cc00286510c2e3a8a002ccd7199e11dc5cf803d06c2069c5f180450506001403b86190d0a14dc0628567178a07f42c1406d87020eda02fc5a90b4e12442b2403d850e09f4141803d02d605a402f8699092a18f4715809d08d62d14198806d197111ae31e8495050e09f41418333065e01b45a0409d8c7a1254143827d05062ce46458335190e01b67168e2306fe01b202fc05f007a05a463380fd007a1494234849508d613140b4816b02a2128c62d803d02d6027262dcbd9008a38e476c8c35869631da251ce2318de00b463c8c6b0ade128c753446b88d600f40b48c6288d7017c01e816901fa11aa34cc05f007a05a4633446b88d6319c292c5ab0b520bcc6c544c5807a05a459a405f807a05a402f8b34862f0dc47344003898a000c34c405f807a05ac02f809d82d231ba02fc03d00be38ac249832d08e601240b4815118f6321418b405f865a012401e816902a2318c71c8e0d0ace39f2026c5a90b4e124c2ad403d82a2017c026803d165a0c2c60f809d184604b46128525186a161c2d285a70bce30e2292c12d184a3124619833300e61a8c3508e171cce00d43068bb117a600e47a3409d866614946128c491866316461a80730d461a9c70b823d013931662d485a70b0e18c2292c2f3066616ac1ef828907aa0f3c07e8525186a13ec2348c3307e215bc25145258666112c01685a90b4a11c42b6858d034a1a8c5d88e1703fa3a9c2928c32813b00b401a8bb1007207f404a807d0e922f4a01ec04d007a2cc404e86a10cbe191458f45e9864a00d20b7c5a90b4a05ba04ec03d1cca017c01e804d08ea0544225809d16a212740a88391168216a42d385670ad22d545ac85e9064a2cf4318c49106fe156a2f4c1510b5216942d38ed9169a17a41238e08872315bc731409d807a013423a805f02a216a42d281ff18b23124739403d809a00f404e832d008e0e4204ec03d0cbe1a843188e17009a017c0a8809d061618d470f8c5b1d4a00b419983031db20ebc65e834b193d3a9664a856f190d316e23a849c8a6b112c1998534813b0c2c02f8c49007a197c350804d08ea387c0a8809d066612842b383ba813b387c0a885a50b4e320c64a849d0ace15a464d8c97013a091c2f5403d808e01340a8803d06660cb41858c4119063aac62d4e839906316e1a58c92989316a42d281ff0b22316201ec05f0c6a054402f804d007a11ec62486a7047a316c0a8805f009a00f423d86451731316e01680649893387c0a88475093d11ee23a80471dc6084c2d38c41089618d462b8e39094201cc2b3856f18b6312404e847b188938e60168f428c6b16a42d2863383fe149223dc5a50b4e112474a85670bce317a0b7c1ff18b100f6715803d1c710136319805f02de2d146148c4d02a200060238e8319460d2c6678b9f08f63aac31a804d047a0002741ce83173d18ce02f816f168a30a40238c4d02a20c2c713834b199e06ac75586330c2e2e7c751c07700ce2df2750c58119b53a760658bc49d1f16a42d3855b0aba0dbc1098e8e9d2314b46774e8f9d461aaa5f2c5ab0b520bcc5f24e77890e05e2642c5a50ace15a46428c7880bf017c6318e2b1cee31bc2538e7d9ca631fa73cc5670bcd017e0bc8b351cf2319c1938c1b02a230f402f84831cf9017e61e8c1b02a2017c73ecf0718ed017e0a885ab0b4e13bc0d3805e9cf316ac2d480fd05e639dc637845f17c939de24b81789ce7159c7318b408acb0dfc2b24e6f865a0ccc6414e6d8616389a735c3251ccb0c2c59c4e61888e127272ccc9b064e2d62729c5a51ca3169c2f34e4f9c9e2d0464f8327190d393e7278b390656320a727c32306622cf2723c56d18f538ee1858c829c6315b46354e2b8b5616a407e82f108d6110a713cca319160c9c5a24e1f8896112464a4e0d88960c9474a4e01890612ba6dfc3471405364e15c83eb1b651a760508b971cb5160e70a8361023a0b2c7428259047115f62be8d231ba20cc46ef457d8afa349c1938dd68afb0c8c1958d1a8af315e42c2857d0b06370c688832b1b7e0e1c70045798b0a15f468885830afa16146e18e010b0a15f42bc83871b7d15e62be8585009215e434e8d928af316142bc857d1b9238a40b58da91b021154015869b1a611a762c2857d0d3a19c472f469d890218dc6a0869d1b510196023815900c938060648d688d57120473c44c9868200c435584c89a1700dc08646df87f61b7c7c64c3f987e28fa684cd090646342a6fcc3fd082a39443094df78afa160c2bc858508ba37dc6e18dbb06ba37226fbcaf70b0a160c2be8df7157535f614d8d7d05c9107e1fd841e9bef0ec46e14df3854216f26f6c3b3082d377605082bb196d))) (q (ReplayFast.packedGroup 6 0x88e11182f105e633dc692842d086a12ac17982f7080a0952111c2f3034e0c8c1118d2084ab15e41c44223834e0d741114235873e1fac1cc87d884633ccc2be422585e60bdc785422387621f620d3c42d086a0bc468a82f31a260ca468b84ab0af234641b883b105e60bdc78587ea823b102c08e416f87fa0aec30f416b838604742f185df072a1bcc38682931b7e105a0b2c4811d79057617982f11a12340c68685931a1d04c6087819e823b0bcc17b866881f70eac1d987de81f3089411140dd884e10c42694077811220b2025c44d093d00f66708d00806b2c2c4c384991585001601b830280030c2c00040039c62391c6604001800604740008b4500ee2cf2000c11d01f2000c002803d0002320c65182e9089e117c0ae8f390c6a2efc65780350cc2012c0548cb4809711b42418485091232ac6588c23096e13cc07d85f4800301dc08e8005007a0a1c13e80dd009631340008c2881bb01dc626815901ba30a208ec003023a3a0c00180050262057431a8165070232d20b2ccaf193e0d7455d415d8006319a098c11d02620d2c1b18ce88263047461a411f8ade31e208ec11d187a047c09886a10cbe001459880dd182e057423d413181f2001459880dd0a76305a08fc00318890476098846f01f2111c002803d050e09f408e8b3902ca127c350865f023e012c60f411f8356047a08ec0f9088e0014264816b1636001422384c90986059476c86a31c2e001401e828704ea06843338b87006a2d7c0fe811c82d703e40028447099204c424b803d19f63b6435086ad02d6069c0d5836116d105ae23784df01f104c607c84470006001464184c916ed03e600180f90642329a07cc0050b5616a407e82f300ee03e46458ccb08ca2df42928443189a00c4614846d091a333c0d58b4502b2011c795806482573a9c707839081f300f4143827d01f2012c0958c1702ba2cc2095c15b02ca2cb207cc005007a25d206ec03d00eb0a1c13e804b9c5a0d82001c005007a0374001804b08e601d47a680f90ace04ac73181a50d42399c76e8bab02622f2c7148e5f176104c62398316825701d406e803d1e9a2eec0658b3880eb012c239800301ba0e540028e1f02623a9425086a11cce01d40958b388263012c00180dd025a04c41ae8b508263000c03ac005007a25c2025c00301ba012c002803d191601d4669835d12e101d60258c8b00060374002803d1e9a2f141af897080070374025803d00062d1403a81310096000c6458b4501ba0014669835d07e22af43308e670462335c7508c6e8263012c0018c8b01ba00142d2856701f2334c55f835d0ad628b46378cd703fa0bfa001c0dd072a0c442d483d50b4e0f6c00185670ade15b407c8b5119d605743648c3281f311a4098400380062ce40b28c408007012c2d485a519f618cc02580dd08e633ec2258005007a000c232823501f22d445918ef9006903e60b280cb1769000e06e804b08e633ec175800500062d440b28c5680070d7455e80f916b216040018b5481bb05bc635825502de05ac00285a50b4e0e0c1e78c7b0afe2b145658ac908e60fac1fd84110d121a2c1708deb0b92171c12d82c10b6612dc71a80dc879f169c2d28e79070705bc63f4255809631bc0b7c16f189209541c08cec84ab05bc0b58255070233ba144c5a90b4e124c114855c84ab05bc2c3804b000a16a42d3838104aa0bfc23983cf0ab615741b7838304520a2460f8bb117a600d402984a4879f05bc1c08493187205bc002804b0b0e0e0412a82ff051305bc624838100aa001476f866b1c2e0a2217fcc8b178a00d43308e6705fe124c72f8c2885ff16a42d3855b0aba0dbc11486ab185109562c3804b000a00f411a81fd084e095411482ff168a30a4747815918990bfe5ac8c3902ba3a3a0b7c16b0622001401e85a907aa169c1ed8c87198205bc65f82ff079e2f0411a84270ab63a042ae43cf862216a41ed85a707aa1b24612864100690bfe2c08cc682df15ec0b741c592f225c428489628007112c279856909361a8c70b86b70a6a0c0c17f850b00062d220b5c1c506c605aa1c0c5971ca50d8e2d285a705c617b20b5c04b02d5071623e804b000a336c6638c9b0896071424d86a11cce3b7c0278ba8838b07140b443218b56169460c428999da326c2f48bcc846b00e479b41c5989231fa0b5c005007a33ec4ba416999b615a467641318b52169428e409d83562562025c3d5062200f422f8e01168d0016002804b0616393c04e80791cb1027618580050096393c65a80798b4a169c2c985e68097012c0028e6c80bf39bc59e83251671012e002804b1cd62cf2025c00506660cb471d40058096001403b805f0616322a03acf4d1d39017e002833500be01e403a81650616310203cc30b0ace16a42d38c8700f218c464b40798ace15a4631816f192901d6185803d190e01d464a8079183e385431e821306960dbc1bf8c93192e11bc24e84f30d4901e623a834b19261274350865f0cda2e6203acc4918c5017e00285a7088e0c2c6438e1f191e01d464d404b9cca001607e85a90b560bcc0258443091a11b41ea83cf07be0a2427d8525000a0ccc225803d050e09f42d38b2d16aa2d3418e81c5163e06d4598815b0c8a256c4b0865f0a5a3ad2025c005065e0ccc234846508960ba413e82830096010402c805b164e2cb45a08b4916a2) (q (ReplayFast.packedGroup 6 0x9c4103407780ee20a212dca9304b5044e008846502250bce0068e9684b72a541ce8a9e825f14b47c640fb8572005e14982da80230bd4097825b0fe6004421280fb05e617c43c980170d9600441f387ff0e6a1fec11383fd0bfd0bce097825b05e60e6409742f5825e1fcc00884250f650bce07b840f05e504be12d87f3064a04bc3cc87ad07ce0eac1fd84130d121b6437980ef062e1c84161843d080a1e6a0aec2d1038104be3f987c505ea1fcc09784150d121b64192825b05ea03dc18b8405076e05743928d990f690bd6181815d076e1024179c01705e60bd41a84303864a103418143258fe60d043f1825b05e60bd43cc87ad07560fec379841301de1a2439086d9058610f4192879a86830d04077870686831fcc3f1812f0ffe1f6c39a8293075611ec2094325880a3eaa181c3170de90bde34484168443075c1104235858a08d2178c2411c850076164801c85d734fc61b8db685cf02840b742818bc2395a12dc0f50fe60a04008825a850303cc3f980f5089e1c4437283fb0586105434486d905c203a430985290132005c1798ee50605096e21286f4846b09047974231858610f2112c00118022fe41ae8c0e841733940c78c5e82d70fbc1aa80890da503866ba8d7902b233e206fc29b072102de15e8696805b346c0168d22814f37246e285691b9500b61928d2880533bac3138028802f005c3f98011077600b202fc2a71f29008602f8e26802f10ec21a834d09de00b426c87f3072a10ec21680a7058e03cc20b8017099e384405b401785e6008400b82f705420eec1db85e517f60b942c383f0814f1fcc05384910b4a1f8a053c801072a1fcc20b868905e60bd434b82bd1f560ae43908b290f0500b6016815d0de900b63f984d9087610d421680d7005a13bc1a68317099e1f8c0b58dfb01c2029c07880df0756105c70180b681bf1f9c682872a814f035c016834d02d637ec3f9831709b210ec3f1842d099e0bc42f6820b04b60a4c11882251bc6037c6ed835f0fce0fec0534231805a0d3418b843b086a13bc06b816b1bf6038421684cf1c0505ae3f9802d069a0c5c26c843b0fc610b42678275050e00040b585ed19ca082c0ce822484171ea4683880682d71f8c078804f016e1054097c3fb07fa1cfa05bc6890d160b846f587151b4a08d4403404f80020a1c13a819c805b03d402787f30022057407787bd076600b2027c7f30022174418b85f0805b057421d842d05e60bc46a48ddf1bae349c6da8d35009e019c3328de3005a0c5c267402d85e2375c01682f31bbe05741738021002e101c2e980bd1bca35bc30683770cd61b8c77b872c803b0a842f082e48023004400e815d01de1bd200ec3b700220b5420782f305ee15141c980b7003a05ac377401d81de0046010801708de004400e80bb0992102c09783fd0b4e126c24c4189851e280a097c71d0e321c84396828f07f2280c32e867b0c5a1c9a00ec01d129104761258fa2803b1cd408e801d076e057405187b4803b0ff423785df09ea102c0108017023a02f42a382cf0b4e007436c8689025e062417583eb15e506265ef8825082504be1ca8597082608e41f282811bf504762ef854708de0bcc17b8407023a0e4c1ca80990fc613d439a83fd1f5a00761fe841901d20afc3b3401188de004415280f6802308c41a085a7087610d42168021002e004400e82cf0a8e09141918e4303b602f408e858b041608240978f11031232ca1a0c5df0042005c05d84c9076e05743df87850e4a12dc3da423188de008400b849f048a02ec2648231093a1312118c017004202ec2648231002e008405d84c908de10ec21682f11ad603dc5d084cf1a5a35c41a084850e4d127e010801709460b3c05d849f09930bcc17b84070a8a0e4a262c7210f361e0c3d484b7874612961f58ddc8947070c00b8021017a0c8c24fc2310042005c05e8d68846308c43c480a30e3912765d080f68933396c24c82b70f0511a614d846888df11bc07a86e488df178c70e8827093a0aec237449d87fa102c2f182c90386169c24c849b8db21a2424882ea8933396c21e878889230f9422780d71bf512362ef8948890b0adc3f187c708fb0e8c0518cb688f70adc6d7447585aa070a237c2bf0ec511ae044869c88d3093c172444f87d21bda225c6891bd9111e1d6806301a510961dd815c8823034c30e865905b50fc605d839287bf36640518b96879f141414986870c921b5c13186c2873f14a4797439988160c5a14cc7531be20a62190c2b906410e5e1f982ad01c50e461208efe87070fcc07143818a2e0ca6153820a8647076c1678b8286430a3c5f78bf28157075c29880aa862f169406b83f31bf5037e06f8d5486170a4c50143038dfe028c37242ff85721082175c39708250626087813303110ba61678b3284b705743c942558522214211ac7d10d221d7a112c7cf098e1d62111c16102a6365a0d3c279033500a60c7802882bb089421682f105e605740d38435044508c605080a50e590896112815d05e60bc46de83271b71089617882f302ba069c21a842d095615e41128234844712ac2ca857c834f338c19583350662373a0aec43505e60bc40ae81a719ee08c469241a785e60bc40ae8435034e0c8c19782311a3d0576111836f046a10d421682f305e233dc69284ab0afa16540ae4223834e088c3e982f90f8d) (ReplayFast.packedGroup 6 0x4405640c780223042059c0111829027600884ea812f0044059407d802213a203cc01116c501d6008821c80e700445b3406d802226e2032c0110aa1016600881ce80ab00440a0405380221502028c0111f7501360088fb28097004473f403f802239d2019c011012d00ae0088442804700440114029880e15142ea400588e211247544003805600a4001828704fa06ec000849702e600fc60d8b95187a06a44af4003800600141dd402187de1b4a002c04b000600ac0198003000a000414182750056162c1048029092e33ec4b2849719f6000414182750b1608242bf83d507b601344ba80211c7e0edc03e8392809700ac0148497000205ea019c2830c7a0dfc13e84951c4608e435d828704fa38b2001c02b000600cc01440499dfa08e40a34033892e33ea001c0530056012c07f80030a4a119c02880290092000414182750412125c019859f145e013401d83db0c7a0f54745838c806700ac0018055070e2f640648b34800700ac019801100521134015804b000601442d485ab01fe014c02c84670886124c02a8c7b18ce0dc41894059802200a4226802b0096000c02a805300a203fc0938497000216ac2d4827507aa169c14183db04120164231844308da124c25083890b3e1a845608977159628bc73383ff0276319c76e8a5706e20af41104059805631cc0158029089a012c001805118ce3a543518e3302122dc202ac02b18d5014e0158c6b005200ac029803318c6319c02a8161187901560968b34800716a41ea85a707b6159c364800280a7012c014802b092e00040bd807480a300a40158050809700a4015804b00a331ac19a8b34809700a424b802b000205dc01f89748093047c635403f80022fd40ab8c1a806700045fa40298092001403c85a50b520014015805300a216ac02c804b0052117461e80330b4a31e402a81c4806700cc59a40298b5216ac0258029086e12ba014c0110b5216ac0258be5088612247268028806700040af8bf4805338042d285a900a601442d58e4f099e0a1c13e81bd000209d40ce8c3d007e00cc014404b8022331402540598b4a3944002405598d6318c1988b3480a7004400085ab0b5209d41418209156e16240298443091205c42594053886e12c2028c58917a101360008bf518f207ac5db40438002010c5f88b6d03263142025c4a71da501260158c6e808f2be432b40438002011c0218c06808f063c0c68b80808706445b24033807e010c0c78033013a30b2021c00117da08940d589f8807f25344db82250067054c0af8b2c80570d8c00240298002302c0c78cde800b0d040028033196a00a463f8033196a010c66d802b02da30e462f848117163af45d4402b8086336c7948c7e8053331c1958b58800b010c66d8033196a31fc2d3800506de011c0148c3902da01344bd8e9112ed00a60088c7f006632d40218cdb000a011c2d585a90b4e00ac674848318be00a4221803f0f81011e2c2859919de0dc4663403f86de16a42d3855b1d221eea014c0011826117422c8c9b00523392015c033007e32d2002c04319b600cc65a8c7f008e00146748479005619c431b8049187201547558c5e80930f541ed8e4907260e2c2c3828880571aac18c8c3900a639245f440058022011c0218cdb006632d463f8001182616ac2d483d50b4a0f6c241802b0e8625e474d844319da111422e8c9b000a19ac3558c391c920e4c6fb8288800b00dc70b8e33000a1424085402b800200ac60940478086336c0198cb518fe00046098973005705b461c8b5918be1aac01586710c1e019201fc03f1751010e5ac8043006632d419684730002304c025832d0002304c024802b1e85010e0008c1302c2317a019c341008e331c028803319b63b2c1868be9179a03145ac403398fe011c66380510002304c2268059179a00cc71986a306be33bc23884970b56169418381691cc23bb467240338002304c01985a90b4a042c02181e719da164474940599caa01460238cc706be33bc63f8c9b00a22d6402c8cdb00e601b45f4407380e6000460980370e9101ce23880011826115c01b85a50c1208f471986a7021601cc25081e719da159c26b40598002304c2438ecb0b322fa41808c5f008a33940c785f280a3326c0288cdb06662d62028c047198e3cec63f4047808e326c028833116b10146008835f19de011c0288cdb090e16ac2d480590f72110a02ccc9b08b633b42b5835d157a12a44b840518002304c64d803718fe16a42d284710ada0cbc09581a519da2f341008c4b0345011e028848719b60e441af8051092a121c06380591872011c5ac40c799de336c2b68c39072a0f5413e828307b62fa41c6823f06ea085453580c7069a166a028c39506be33bc0008c1307aa0f6c1bb8cdb089a0e642c686a10cbe032c5f4838d00a218f461c40cb86be33bc1bb8cdb0002304c22683990b1a1a8c719805916b200ac3498047187203fc29284630415011e0008c1319de336c226858d0d4638cc015810b03ce1a8432f8471072a31fc02380cb1dc62f341098e9f00761484712859b01e2094a1ccc37719b60e4619a8b5886ef00442d585a908ba33321afcb59070e2fa463f8c590192331a1a6ce9f17990d0662f80011826057c5ac41a3993633940008c13050e09d45c581a3032626d2192c0271be90c5e1648ba686070c7477242f584fe))))) (q (q (q (ReplayFast.packedGroup 6 0xa643e440cb81960b6c32a86570db237ac64e87390f220ff472d41c1998a02ec0fd8201070603ae07583310e1106562c7817482e70ecc7d8411f81420702075c0eb06bd040e2688da481d70c4c3788313198a02ec0758c050dda090c380834102e503ae06c85670426094c0fd832b0df20ebc15987010e1e0f9c2978420817702ec07580ef0e0103ae05d80ef023e03ac153810301fa32a410740eb866233141898253066a0d0408f80eb01760b3411e8c0502e705cc144847f03290a261f386f8832b0e8437e41738d2a180c16d82b50dd1047e05d80ef017603641988cc50626047c12982af059a0cac70285eb05b1047e05d8c0501d60cd4662824305120d72075c0bb066203bc38440cb856e0acc38d40bb86260cc405d8cc5066a1cdc38980f70e5e03ac74483b305221ca40658739047a0ac46d540cb801e040400a801b18fa0ac413180cb17fe1c5a075c7370766190c39c83eb1b261cf407582430e36042c39440eb8e6e03fc1298717059e386c0b9852918a502ee19a8331198a0c4c05d875b05220adc3fa80f707fa03ac40183eb0ea6066432b80a11bd61e3c4f18243051903ae14882b701aa03fc11e82ad07e6170c26187530332195432b80a10db20b843c780eb04860b3c165877d100a1dd42d18da5039205f40da81951b1d02ee19a82b706be02ec08f431987fa0ecc1f58412823f003c00f809506620cd41cb828d023e0c6463e87790faa0fac6648d7e86331dfc04487e0823f047c63e87fc823f1de43ea87e107d60f3a05dc35f066a0adc6628015003e040c07e8243054a02ec1078087023e0c6405083630faa1f841d984a486c70adc63e83af0fee0ff40c743198f0e31f43c8411f8c8608f418c874d0f161e1c14883fd076611ec08f4319862602841b185cf05a60c6416f8d631aca19642b587ca86c701ec3fc87e507660f9c6ee435f862603da1aec6f918fa1c2a1a6c3a507bd0cd61988cc506260d343ce871f07fa1e941d980f7066a1e9c1f58ddd08261e0434582431bd61a1c3bb43358f4a0ecc07f800f003e08f4158879707ce37745d6878104860b3c1658777012a1eac3b28507011232340da8d4c86633314189824b06620cd438f834d81de1bc219ac7810f3a0ff472d86d90d120ff4197879686633314128834104960cc419a834d0e360ff43a9865d0cf60cbc3c3434d998a09441a0824b066a280c32a86d9096a1cc21a0c28f05221d2a19ac77b0f161dac397828f1afe075c42880a1177219543f481990ff215141e280e71cba1dba198c0ef0e050cbe1d5811e8657169c16a8e0486331dc43ab81c90f410c4e07a8702861b136417581ad035634ea16cc42f0882169428f8ced051b0a34401877f0a0e1f82146c28d0ef2140c3be415b9aee056c6c1415599fe05546c3428d8a0a14243ee428985660ad43b0428783ae2ffa141c2b904e909f61a5838e84eb198c36b86031afd08f606b85a5055a3812112c5ef1c3108862ab8e5c843b04440b8420d95e20ed2105c1331c85010e013829b02fe066c16380431e3211943a88e05012e3a12021c2c705360b9407a80f304160a0c0008209050e16a42d2851d03360a0c00082090b56169410680430b561b9c41e880b107e02741f383ab1bba20da105c283000208242d285a70a32179a0e0c39b16f506661b980e8826b16841f785fa803304d44f480f514a200644b481cb14de03bc532890107560ff416f8347023d006607a8a5114de29941d580ef12020ff408f86950c060b7c00c8a1f054a066453b83f301c6022c04680f514a229bc53283ab01de24041fe811f0d120b8409a89e9056a0f9c23e8a69175a32dc04c878d039206b44d68da51bfe04c453c8183009613345d0831f03a23ee20ccc0f514a229bc00c8a1f14ca0eac077890107fa047c34a86030d1637ac1f3813513d230bc72084c3039204c44d6413581ea29440778901056e04d41368271054a287c0e084ed14f2300c32a8d7e826b04d44b48a6f01de24041fe80f514a20adc53283e70756047c34a860305be07344d68f8914f2323426c8198826b03d45288a6f01de240415b8baf0f1a04d400680130032287c0428a6501320f9c1d58cb6803329bc077890101ea294415b8019068e35fa09ac0f514a204d41058a6f01de240407a8a51056e36bc00c413581ea294453780ef12020adc5d7878d02fe3e240cd8a790222008c09a81bf09b21a5c1f48a5c842b0fb41b2420b852226b20f5c1c90d9d07761d1841282ef00cc2ec401982ee105a008c019002600420e8c5530a9e00aa0e7c0ef10e9071614982d882db0da40b6843c837b15142878169032506960bf81139c4206ec70181130335068e0bf8f90833306640cec2b907f637020ccc1bf0f1a0a34148828f052626b450f887514ee05fc71083f304ee3c640718f911bfe299426584cd0192385462183ab02860f4c17f81d10a5213fa0cbc2f90685064e20385d483230fcc7cb8643025631720c7c2b7031b2e5c0744177875629920b9c5051b5905b633c862282d3139c270802a8283065c0cc828a825b16fc1e583d10bb2381402c4055886209140ed8433084e0152095c2ab184209cc70c84cb005500ce2458e19097200ca08fc3e70825042e1498f751be20c2a008c01119a90426008874081e3004466c408580220212065c01103b90326008888e815b) (q (ReplayFast.packedGroup 6 0x3b222fc6bb08bd0876419821c88bf39dc0b8c17908be05c2248c4070d5e1aec5f3415b8756229a0abc15b1af636240ab8db08447088c6b4448b852e2192244c3ab157512167b4819e8903043c3f68dfe88f71aec743838e88f31aec7c181471f3e2c62186c30d0d2d11966da8d2702b2366a0b4c389034205a42674389834211940cd40b9827e02e476641c387d60fa44ff40e1838609dc014854504e603841c4447587662aca080c6cb07ba153c08042858a2e2e941c0410984f20a140c18109007e17da239c40d062911be15c82b3120911b620385df1725117e22f84aa88cf177c23a443396e6008a1acc3570819036e06d835888530eac49341fb8b4e05fc0fd41d387fa074a133c40704cd0d46265842906bd0cee1f982a900f2139c1af840d0066077a183c4071dca0d442a78553067610340644227817202c401141e591b6238c11388e083a32b9c51b802115a103f61f9854903a203f20a6c1e50866053216cc3cd1e3504260ed8559021107de18382d880d300040fb4051816a01440258068889f28ac5598f931569074629f8577089d00860448020805b0744016445d8cc62a5a227c40d06bd11361ab84fe88930f4c636443b87ce10ea222ca8f150a198c51144438bde190a220c3e707d2245a21dc3e915a90c5e7c18f9f062d10de0878dff033e16dc3f644358026002404a4223818a354203fc0d702fe088c03f820a885f2bc45768afe86270ebc044831280b309cc02c442d865e2b32212c3e707d22b3203ec5df04e603f4610807d0a86175a211c3f3081f177c1c4440d899a132c01543ff95e23152125c24b0a2e152a0f7c507011207ba1eace0b045e13f42b043a985720ea21e7c3cf07a90fc61f584151c261a421edc08716fd078e2d481e287330ae415b893684bf0adc1cc400784be001a1eac25f0d050f3e12f85fc8793097c2fc43c584be108a1e1c18101590ede15b82b511b90ea615a8a0a872b0e5445843a18cf60e6e1d5841687330acc47e43958d0e21821c8c3ab15e90e2e1d58aee80eb177c139807486ff0a9c26185b706fd01d62ec853d00e90e2610f80fc870f012c7c843838a2e17946be41e983b6090c0f4437f841e04145e7437784f225521bac2cf0aae0bb21b9c1df005503860708c6102010d6e2a4853f0055077e1ab81de85db102c176425f86b61f5c1ad825f075a1eda076c40900a203b21adc25f07620eac3d8434f8bbe00a425c80f080671734019416388b611641af408188160fcc2d280d70bbe190c7cb821f0a1e14540b180e107c60d6c040839684bf097c3f84313851e141c18982da84cf155c13389c485df0d9c130c087072d097e130870501ea097c3d14267869e0e4a12fc70504be0ff4133400f87e6003a176c5f10bb1099e077873284cb1a440e48c4684c30f9c1b9425f85de0bb420982650d12098412f83c884cb0bbc176827504ca099c73d437387d21f0a007c40b001d00ee1cb803b1d3e38f4231835e86d716442cb85be837b09140de433381120cca189c65306250cce2838312865b130c194c50106bd0c9e12e8b9c83330adc0cc431386d60efc1b64281819e3d942b84223986202520adc22302b508f61d98d4e83a307446ec83271bc10746199832d1ba106960d2880e82bf1b64170815e837b076c19440218756198c01086d5078619ec197419387f60ff44964191928a0ea449641779c8a1b440c980be82d312e45e4416388c212ec015400f801e05da095c00f05010406007816881ff003c0e84033801e00ca07ec00f025503c6007819081c3003c0de4055801e0152064c00f01e102160078084818f003c06440ad801e02b2059c00f018d02a600780b2813b003c04e4097801e025a03ec00f00f901e6007807880eb003c03a4073801e01ca036c00f00d90196007806480b3003c02c4053801e014a028c00f00a10136007804c8057003c01540238046003e0708101001e0544054800f01fe03f40b18313047a1e82070c0e1001d040618987a1020208f600781cd0479040600780ff01fa2d3a007c7450202003a1b8ce5b1bd2379a1b4c3e902dd09ee13d83d70bb507161518cb282ab02645c7415387d60712070c0ff01fa03840a9815486cb3e0c7cf85d486c70fac28286c50d0d0d7e1568d1c834b20843318816804f0aac2d282cb02fe009c0f181a486bb101c2a285df05a6176204ec245013905060008140823f0aec08f4341851e2142097c3fb025d0cd606c8b248023003400842f1858a0bc2191c24506450cc622b8d0a8657006443a43098552310a04ec2cb01390b6671b8308855f0a3c60440c7859e031a0fac00103e901b6122806c853f00bc34d4299858a0a7a146c2bb132101ce16780728503101c0bbc2a1059217840bb828085130b242f181c284eb36bc2094263861a352c0d48d9c847b04043ab420b8b4a3072080c0fd0202070438141fb85a60a2a0e0c2a90335007e00f875282bf158c0d68da4815310dc21780a882a703fc07e80e102a6057c67e41958402094a075c3eb08f9032e121820a81770b5c780401f8caa0b84081401b85261d4a00ac27504c62ffa007c0ff01fa331405d8195017610bc220852301d603bc66283130486003c3d287810f3a1c7c3ca83b301420aec1f48cb6801f331405d80eb048603bc280800f002a007c00d81c10eba032c39787550fee) (ReplayFast.packedGroup 6 0xecc2da810f103a0cac0e0844303b6090c13c82f50a02021c1404101811a0ad4014805d021204041fe84150d2a180c00d8b1482130174014808d0bde25041fe8a99082a1a2436c8e5b16260ad420a86950c0635fc24f81eb0b4a08f445f81ad07e63e5c321801913a2263c52484cd16f2144c12181c10212371a080c9450952251a046c9fb00ba00a448984150d121b641b482bf03a603a4038806f013604040468697083e136c26e85eb122610543458deb155e2ab4545879f07e23e4c1d9852b1362289c54b83bb03ee05bc6eb408d805201744898a9102022ad41f889b3082a11d43458deb089e17ac046416f85fa0bec1e74037852a141c04483330ae215d40f980d31f3a00dc17d82f908e20df2080c05d0052244c20a868b0cee19d42f78a8b14fe22147cb86430986140410a8a9681c300a4558408d953a2a0c0fb8b568053023401483fd056e038408081c3082a1a2434a86d90c0603a404c84b51afe05bc00d89eb0646277a0b7c01b06ea27aa080c0e1005202340b7810118e20adc1fe84150d121a2c34a86d91bd6180c07484b503d635fc24f809903ea0a4c61785b1098614044de897d060a28d20faca61064628e2080c0e118e204020b7c0e1011a00a41f4810107fa0fa420a86950c060adc6bf86890db212d4074809906560c8c00d8a468203023401483fd082a1a2436c80e1096a17c470d832a81c300a4070810103ea27f423689e50142254c0b741f581c204040468029056e0ff41d984a7082e0a441478689132a276442786d901d20264042410181c200a4080846d14ba2b3c05083e702dd0406070808d020226f40e484968203023401480e102020adc2038a5d15c62714253828f146a0cec44d410187fa396c36c844b15c503860468029056e0ff41f484150d121a5436c8603096a35fc070810108da275c5d0884882030384014808d056e07d44cc8101142107d6070808d00520adc1fe83e9082a1a543018d7f0d121b6425a80e90132101c0fa89d7010a2122070c08d00520ff41f484150d2a180c0f582b71afe1a2436c84b5068e11b4070899d174220da1a3c029011a0fa415b83fd082a1a2436c84b501d20264203832b03eb27142ab83a0810b0cec042402980ba247402e88df011a017401481f4860f0a4c6d74153856a054a0fac2b503ea24fc0a988d283eb056c1f48307127e07d41a38e40860f0ad40e5893f11920a4c0fa868b0d2a37ac3018c2f0b6235fc2618501060a23c20fac429082d056e15a80f1927e12a449e4029811a01740ad81f50bbe00a410f84e101e203da0fac8d3127a072411e415b811a0ad4203805d0556056c23689c51252105c34a8603093e35fc46488f10486076c08780790411056e15a840701c207d40e588c9127a0ecc2538417051e1a34478881d0c02043c0ad41f581c207d432e867b1252105a0adc33b02b626840e041f5847a379c481408d93ea0c1c64c805d011a0dd448782bf07fa1054344868b0db237ac0748099064611140fa8aaf06a70fc44d841f586ea026469c832307fa10543458deb0cee19d417581f50687117451341f586ea0c8c16785571c36101c5148a9b01120be4444836705520f1c1a9834303ea130c6c88238811b0c1c0468368870f294c34889a6811b3264046436980ba243a183c9f500ba0c1c48782bf080e27142ab846d13f61cec21c8cb6860f01744878a8b14a202841b440298bbe00a2046c3fd082a1a2436c8e5b14a102161cb83f3060e0234045831f070e021221cc09907430d2c7dc421d8b9a2d8407f415b8a52154c2a78571081a0ca2070c5df01c1017602e820f08fe03bc0ad41ab8cba19ec20b83b10d8d056e251815b18d1017602e821c82030a44253405d8202083c077805d0356337424e88408357211420481ea80bb083c08083a101de22fc66e83fb08fe03bc15a8d07082a0cac34486950c96180c6bf8de705b621940d5825d00ba085a204c65d0cf622b420b43a188fe03bc08088bb0766226c1f488bf1f620caa080c101043b03bc42b4101841e119c0778101056a210414881eb094e19741d088a8820311fc0a480ef05aa119c0288409010e0404129821d00ee127c32e867b194a105a204c40908670eac1d988a88813026420b87cb0d19017604c805c86b716942f78f970c8611842698439097a3b8202ecefb04f22d6c23f82ab08123e440d0819b1bfe0e24265840d022e11e41ad831d00ba10ca107c0ef1109040616a8051022e0aac0cd819f04fe133410785b7020112ae1488a0282a70724263815289530a4c253c3b31b55128e45e84a186160caa24fc1cb05bd127614881c91ae5126624c888a83d70a440f542658526099224dcb8906cd06c60d88216893321ac0b98886892f08f4571448396b61464015438f818e0e5a1b1c40509ed058e5a1816285d729ec5408021144107fe2c08597071d07d62c08597071905e60fa81ff0b7905c62038179051205c20b1c1630955098e13182ea867b230c1b1886885e312e424184ee809f013c14e86db05c908a61d983ab15a105361148fb8801b0034088814c83e30bc447a892b0112141c0f842f18d0e16bc28188ec81db155c17840af87d20f9c56840519df602bc076833d00a1125620389c48927124c42c4171968605c210ec00b043a3a6213ec405138a155c13e449390b61a1c423421d843a))) (q (ReplayFast.packedGroup 6 0x60c027405f80be0f2c1e6824f16b6145c150847308d2152413b859d050a121c1c94165875611aa0a7c85f08d621b2002c3e71375000e001800501ea226a0a6c8431f6220da076c9470d222352047c93f0d22234a02dce5b1091000e002800301ea215a001c23d000a000c02d408381e62072001c003000a03d4072822c80070014001805b81e603d440e4021927e23c401089268007000c00282c50a9a09241f48cd1013208e40ea8ecd046a0afc0e980d5029e0a2407a8083118608e40f0827f04de105c3458deb0d222744202816906c2016c7c8819b0222008a041c4170d12168c64681b30c9e122c45e40499bba21ea001cca5011e001400184071cae020c024836507760592047c0490106001400180f307d203d440e820519a2026423c8263165e0e82024c00507d2000c70d8ca5082e1a2c6f5808301e6053c06f80f5103a009415f8cd101320124047830d04c60d2c7dc88c10a520cf2047c3610299012604c82c505ca3b6c04c80df058a0b9413780490026002404782231a21020e65280050006020c07980f50459020e20b868b0d1200140a782c51c362fac14c824704de0a74079881d12aa020c4e84003994a001407a8002810737ac01fc6911179000e00283bb01e6000c259814f0bce0fa401f80830b9a0e8404c8cd105c632b44044083892a0c5c644403f8bce0fa401f82030592155c24a80ed04823cbc27388a2807f105c3458deb004b0fa42494003800a0eec0a783f5082e1a2c2f3800307d200fc0128083057e33440e9809904fa05c42e683a082e30e9c35d8448810737ac0d2403f829e0fd420b868b1bd6179c00183e9000a124c012c3bb0592093414d8171004a0d5c14085cd09c200fc1d086bf01062ada140c49508be0f4a133c50f0055053e0a7823d876212220a7c005029e03d407985e505422fdc116c3e9103a08566ee832a840b0fa440e81ff9bba21220a7cca5000a03d40a7800503fe0eec1f483fb08261a2c33b868901e6101440e8df9040a18bc6ee8529070a2134453884910b2023411a884683ff0fa40a782c1191a136469e852907760fec20986890db200140798405103a057c0aa85630c5e0c7c1c283a708f608d40498db505c631920a7c00501ea07fc45f4025880a053c1a4831f004a0f8a0a7c14f18d9055617086d9080a3eac55c81550c2508161fd84150d121b642028fab1bf22ae40aac3d902a9080e46f8ddd13d107fe0028289080e17841648e571a8e04ac1e683bb092232940b2cd9b069635246ef8db51a6a11940b241f58bc210344298df2839f2bac574892307fa03820e1c29105262702046c3ad01190036004800c80d3080c03441b187b2099a02cc5df00b106b6127838280eb102c03a416b873a05aa041c22d0105069e15b846e81970b2c065405585960152096c5df025905be15a82b9056e2392084c2b3039d03861f580e082030ecc15b80fb87d603a6149827481c30a4c057c3b304e901764888ddd14a500a615f80d5163a02840eb86210c461894135864d0361006e153804d0b7d0016014800501c202bc02e81c301d2006c1fe84150d2a180c07d8a128037070c1fe84150d2a180c00d8a1881d3070c4728dcd11c502be0708005005204240808953056e0ff420a86950c0635fc4ee82b707fa105434486d901d2026472d8a151a0e1b7c26c8529015e27a2080c00512a6038408482b707fa001420a86950c0635fc4ee816f0212038415b83fd082a1a2436c80e90132040436f85291a0e136401485ef0c86144c28d8f971dca0c0c18f802b097a0e5c7c880c6820305bc15680e102120adc0028029142e28041d984a707d2105c6ee8291051e1a344f6899b13c21874300810082df017407b4109800a017446f410183b6110c1cb8501010e080410281a70501038600289f4811b0be41994005800a0f9c1f48ace800b001415a808d00ba038408083fb082a1a2434a860303d6127c0b783fb082a1a543018d7f0d1637ac49f88f111a6232461789e3021e0944187410181c20014014805d056a25041fe84150d161a546f5860303d6127c4e88d7f14922c544c78c2f098604c2070c005011a00a402e80e107fa105434486950c0605bc00282b500ba00a404680e107fa105434486d901d2026434a86031afe127c0f58e5b149204044e8851706be190c5ad80fd0996103418e830303fe2dac1788ecd0d3e25aa080c831108a092c43d40e1856a25041fd84150d2a180c0f5849f1afe234c46488f1021e094428b87ed03822072002c9fb000a038402e80291226105434486d906d22ae404c82c10d2e396c20f852909b21a2c6f5808d15162abc5288ee507e226c41a182451d9a3cbc1b0807184f237fa002c36901c201740148913082a1a2436c8ab90136026472d868f0ce61a2c33b808d0582074c0378071083e14a434b84dd09b2159c1b78a8b14a23b9453f8311076202bc5138a9705f2022419c833706da018c03083c5000902be77283030b4a2d6c1538517048a076c7668f2f178608241b0861504f2392c08a859d0b3e00ac26085b906f50236014805d011a040421d8441015e08f41d9815f05ed0406046805d02020fec20a86890d2a180c08482b502de03c2084c08d020200a402e82b507f6105434a86031afe127c0f5868d0c02187434482e1021205be0af82de8213234c49e88c911e2) (q (ReplayFast.packedGroup 6 0x29c03f83970996038404380e3051e068c04b8a1b11d628c41fe80a10756063204bcb5b071e00ac04b813e81c7038416d86550cba1b6433d80e307f60cbc05bca591772245a053c17f0552068426185ed014e038433f8ae4814f05fc15481a1028612e421881930002035c165854d181a0a2c70581f901f211442ce405185220a3c4cf400580c603bc0788063016a008400180a700a22b8c1d980b702060a444d488cf000a3772081c0e1094d038e53184b5124502de7c483970bde110c0ca8b8c80a3008407880a7016a000c0288539016d038615982b711f501461fd82b901c60fac14980e100a21c8c52f40e395ce298403d8920814f018c05a800303c203c403180b5004217c470d80b707f60ae405381c302062b9c56980e28207038457140a7816a17c400182cb01ae00840bf82a9032606940a181a10002253c25c8df509f2382c606822f01f2149c05381d081e302d40108a8a81a332646ee8a4a81871a2436c8e5b14b902de5488923056e073a05ac0f500c7008444d4051923e05cc47d402d912a0eac0a74021805a000c7d28051005a00840018149013203bc23f8f891cba14a47d38127016a0a44613806310ed02d642183b3082e1a243258125106d018e08484a680a300b401080030292026407780f308fe014472e85291f4e049c44383b3082e1a24325812510d501460018fa5005b000c0108063005a03bc23f814d05a22e1404c847f07d20fec683841509b21a2434a864b0c060cac4df8102805b0b445c280b508fe0fa40bf8e2103762e8c26c8dff001a341c016400d88fe0364006402d88fe05fc1688b85016a2e8c71080ef01e617b427280510222067c26784591c5a118c016889280c7008407780f31116000c01080c301e203bc079847f07d20fec20a86890d1a192c30e886b016e0af426c8169111221f41d882d1170a026407780f3037e0574093827f042e034406781d700c6021c42e882b04a20e020b4c3f1107103c616880ef01e6388426c847f07d203c444540c3804203bc079847f02d2030c001802105a211fc0798b85016a05fc71081bb1746123c6ff825302e10036155820b03360034028417180a204440cf830102f505a61f48498829b2114148887b0566102416d41038572085c12e8bf281e302dc43540c387d203c4148810301862302081c29107d20672078c84510860ecc0a640e387f60ae405740c3894e0acc43d403786ae030a010c00301c600840b884171f4a24a2010c1030042038c0b48003006e3e9407841438552380c0d284ce81e31a5430181a71afe1a2c6f586770cea03c400c84ab11a503c61f482a91c06068c0d284c3185e24fc0788b5b071e025c206813f828606fa078c3e911da0eac09f82f911d100de34a86030d12192c17081030042038c0b48037000603c472e852900323e9c501812704ba0862078c5ef034e35fc0c880f10c8624a41cb83bb0402370a0d2c2a902fe0e220c9c17f038103c60d380f08323069447b413f855a380c1cb84c3010e126a010c003004204fc7d281718c5a0e6c0c9413f8042038c1f480030442105c20a83fb0321008608186950c061a2c6f580e302d2000c09f802100fe11b4469829117e62502010c0210316023a010c0d711a601b4010413f82061a2c6f5864701c605a401b800303c20fa4047811d8596035c154817f0382380c08280010282130c6fa81d5185e07c44a1410381c600dc48740e387d20ff420a80e307fa05a434486d91cb60062071c3fd07d2105408182b702d2000c34486950db2180c20c8d7f0132044c071854d023a05944d28b9b039a2592071c003006e05a408181e107fa0adc34481130d1637ac1f485f11c36038c09f410387fa18b40018169020600dc0f1846d0a9a0f84558868d0c3a1a2436c854d157202640b28a97144e25b40b88a7e83c7000c0f0c2cb01ae0884013835a80370fcc7cb80dd003501fe15685a50596035c6fa807f072d040e0b480370006040c0f08fa5156a0ff41a981138596035c154817f03c6044a0f0c10307fa00dc001862d0a9a0ff4344868d0db2254430e8ab901320f840b282eb06a628a454d896f02e30224223410382d200dc00185f11c36074c344868b1bd6040c0718002827f04fc05780e10522275209fcb170d22274a081c2cb01ae2ad42278691136605fc27880690381038e17086130a52369426c86d91572026408182cb17aa04fc0998c031f6a096413880c701c60eec16c4169806e03da0b2c2451e3900de07a803680930ff40b2403782d2207402483e9006e07840b883b30429078645e8d47117d05c61f482e710ed00de1fe8003058e05c40e986890d161a3436c861d0c02396c19582e10c2614a436c8ab9013e026433b8647046a22ec1d9817f1082219401b88a68087010c5ba84c30df5074e1fe862c834b239c2da88f2809301240b4c003103a0a241fe81690db2396c195824917aa22fa0b8c3fd07d2300c717416987d238ba024c003009222ec7c4881d06321a2c6f58691108101262d685e700060fa445d83b3082e1a243458deb00921a440b4880a809337ac7c980491046203c7d880df81be20420b4c3b307d20c646ee86890d1637ac3488f93108a20dc41a824117a901260bf82c718060124434812b8482010a02dc6890db2016a027c407059217642a9854f02560f4472b821d081a) (ReplayFast.packedGroup 6 0xc032808307d20e8c00281fe80cb03d405b80f31031006e00085a70036076c032812b1bea0cd406b80f680cb006c1f48003023a053455083f90746104c345868d0c3a03bc0328397010e040c487406587d203bc0a481390746000416785a70546076c06b828b0302050c03280c1048a0c8c17482071146051406340c186aa0fe400183b90be2330c69a8135067e07dc6eb406582720b3c2d382a303b6035c1458181129e046403280c11e5e390c4518145091e031c44685dc818309140fe85f10181053608e88848277076c167824302750526484800513e102b62d382a30d82060408b80ad0291050e4fb8005122104ee337804d0aaa04ec721411d81ea044c079881d07d2001442b411381ea03b600188ae8037006c071cf890001006e001801b01ea2a8407780b987d2243c04ec00513e9006e0008003003501b61dc8d528037006c012c0f3110900862838c2a80370fa400d802500da0082012c813000a212a010c81d07d201441f483f90746104c34680050c021a2c6f582cf0042009200dc01b0c5a0fdc1fe890b17ba37b4499406d853a01b200dc68b0d1a37ac3008881053a006c036c5e317ed006e16788b10766006c010c5e1081601cc2ec842b084e14a40fa401b91660fa41ca400181c6000405c800300360fa4036802108fa0532010c0ef004101b607781a68037038c00080b907d2000c0368113023a006c1fc83a308261a2434586950db219f46f586031b32076c06b82cb054a061c07788d501da0fcc0a18945048a02746488bbd0ee5050e0ed82df039a232c12180cb0c1614a404c83791259006e4e6814301de006c148839905b5047603683e9029e0fe41d184130d121a5436c86031b3204720a7c3e9139a282c1d48143052207241e04113800602e400080e307d2044c1fc83a308261a2436c8d99029b03bc4a0411d81de23540f588e4822728f408980ef0731044e0a1814d1afd01b61f48b0707f20e8c20986890d161a5436c86471bd6180c6cc811301ae04e4077814f00da01fc08e414f91ca127c465411382262c1c1f483f90746104c34486d91b321a54301814f1afe03bc0b7414f81de23da09cc243021e37fc17a8181018e04e47c3414381de368200dc65d0cf6006a071c001117d006e1978af4800302e400d83e90746157c34a86031902053c05c80010036038c1f4806301de234a071c3e90746157c34a860305fe14cc0718c81106d038e1f483a30abe1a5430182ff0a520ae442081eb1736215c0e680cb105d006e00080b90006006c457817319020fec4d5862d0d1203bc36c8e5b11a1006e00188af02e6053c05c80030716076c152813f140a0b2c06b818705ae0fa417f80e30a520fcc00d80cb0bde145c122877281d307240be837e81c70fa42af868b1bd60bfc29482b901c6032c0748b9b0d2207344c240e985720fec07489ca81c7038c4cb413f83d6271a000c14f01720fa40018001027e050c1d182ff0a6600640a183e907460bfc29982b9191a136403181691202313c4f4416987d20e8c17f852d0a66157c34a8603093e25a445d816584a2145c240414387d222bc077838b14d23774498413f800216940a780b907d2000c09f83a300c60bfc2af852d0d2a180c0a180d71bea03bc0af893d049623220afc49f11bd050e1f4813f0746157c34a86030b4a050c1f483a305fe14b445d824b105d050e24f832510ad04fe45780ef00fe050c3448695027e180c078414387f618b209fc1db027e23744ad824306ee37fa09fc9311306057c121824b086e0ffa078c49f1409000605c800300020fa407883a305fe14cc00c817081e30fec0a684a1160900060a781db01720a8c1f4800302f60e8c03182ff0a5214b4078813f02d209144a58b37090a0a8c000893f0d820f0c35840f182860fa41d1855f0d2a180c15c8c8d09b2018c0b283a30abe1a5430182ff0a5a14a403181db0546127c49f8b11131a036416682451296253c26780f082f70fa4582838b027d05ce1fd814c82e30fa41d182ff0a660ae41fd80e910f105a6077894282cb0ae416d829310b6313c410415d867e0bba0a7c0b90006053c0ae83e900c6219407788f082bb28ec0a7c3fb17fa053632e867b0c59050e1f483a3027f0ae46d94107851e07340838bcf04d207b2092c6431eaa3e5a08dc51703790446299868081e306840cf827f030204440568238817302e407880f5156104261f982ad0dc2040e1d18b0081f32d2c34440f181e202e400180ef07d2243c0318aa081e303d405c40e38d222822061c691138d02e605c88be80870b1c0bf80428173000c44280f3115e0fa4031881c816f0fa41738870814f096c6ee40078d0a001a031c2c308f900861c8802080a321644588005103d00865368ddd126d001615f847c800700140018fa5014e000c03180ef000a03c40108051016e270c14880b8816f000c010806301e20014053805101de0fec05b8291119e030c19789ba816f0fec010806301e2000c07780a7000a014405880b70756038a028c0ef0162015402881ab05b5038e1f38274817302c44918a63016b0ff439140b185720adc49140558a9a0b2c06b82a5048a01540ed8b5b02ca02e40c3802b016202745c8811b004608240c28068814f000c03180ef000a029c1ae876d09c6050a053c00302fe018c15481a1034a001407880b50042)))) (q (q (ReplayFast.packedGroup 6 0x3c005400580ee000400180f501260274001800100ee024c07a80190d121b64028800511d605ac48b400580321a2436c800b000213d4002409381ea024a04ec3eb194232641a08a3881272b6c5438a33002a2b32036c00b0002000c2f082290772024c6a9885f01122252031c91d1b322a2a028c9211b322a3a002cd99000a27ba012ca8d1b32247a00dc0f31231002e00d80011142000c56e800b152203bc49180b1087611f200dc0250002000c56b80630002006c077886c80370e8c1fd82bd0a66006c1df8420804b014401280ef000201b2047c0ef1231020e32e867b0859014607680830746002c0288001011e0b3404e82a703b6091443f8cdd050a0e7c17f409d8002337400c86950c0621fc5fe885e811f0e8c1fd808f0236021c40a80a305860632047c81510fe0d0442f40838016000466e80190d120b8444e812f10fd002e079800a80c700041d183fb00c60efc1f38083003623ea041cb3b14b1018e031801901f223ea036c06d1239002e07a800101da3374005405180a2020607780778002226a028c001000601441f58ca115b601b6118806587461b6417b405180020094031891c804b00040018ad680430aec298843e8037181c0528110802f03d4543400b9142018c40a400187d2000c000800b002e008400d86570cba37ac33d8019018603bc32e867b01020fa400c81d31269006e00580ef0006000400d800b002e00841f4802500321a2434586d91bd636640478ba10bbe014470e894918e9009603285ad0bbe3874012406585ae2c1409f8a0509ea1282028cd7f11e100961db8d7f004a2e844d181eb13b500964e581eb1411008600580ef002e002c00d80010006108c01283e907f20e8c20986890db2366434a86031f12008446f402588463e24012865d0cf6074c498402581e20edc6bf8b05061601b2010c3e907f20e8c20986890db2366415a849f1afe0084250893e804323c409c88c880330fe40ee4017801603bc005801b00020fa40018017004200941fc83a308261a2434a86d90c96180c6cc893d00ba0b7c00c806511be014446981cd119101960f588d2804b0fa458183b312620ff415b82750522271a010c2ad01ae169c1f4807707f20e8c20986890d161a5436c864b0cee180c6cc893d00ba0194012815f11b2231409c88d70042236a012c17f05a6009203bc3e91f120edc581893107660ff46ee8413015e1a54147860301e201b61958a3b0272260a00bc01b0002005c1f483a307f2104c34486d91b321a2c6f582d70be238740ad81e4802f006c16b8001000601dc2f88e1d076e01b400b89c880ef3e241db8b0300db129c1498b0480cb0fe41d184130d121b646cc86950c06192c15a849f015e35fc464825d11e22e7409c832a802f2c240a98a068017002c00d800107d2000c4208291115e0fe41d184130d121a5436c867d0c0636640f58a03103a215c3028e5d013214a420d8fa7046621ba005c01b00020fa4001800b115e0fe41d184130d121b646cc80170bbe019403a8e1d05aa203200bc8af07d20e8c1fc84130d121b646cc881d01b20b547c4885707460fe420986950c061a2432582b5093e35fc036825d117621944178b9d002e0caa036c2b51afe127c0578a031316291400b8a7480cb0fa41d183f908261a2434a8603056a35fc36c8d99103a0b540328864802f0aac00b405d85660c9c501401783b6253c09d400b917a000400d83e901da0fe41d184130d121a2c34a86d91bd6180c6cc8c9d061614040368017001620747c4805d13d1005e16b85f11c3a005c42b406d87d20fe41d184130d2a180c7c48857056a35fc4324017856a005a02ec0d9038a091405687ec807f1a5430188790312219a005c413056a0c1a004c00b00120e3a012c1fb09da0f5472e401b807e083c0018001004a00fc00d805d174201b4551890f07d20fe420986890146020c33e8077152d020e1f4809c80ef264c20d406d800600fc550405d807e03da00dc03f004a006c00083e9000603dc152806d07f20e8c209868b1bd601740ed8077048a0c8c2a382e905e6015c74681210196050c34889b080ef000c000806d07460fa41fc84130d1637ac4d885f107d21a4470e814280bb0fa402e406d921626bc55283fd07e100fe0798001004a006c0018113007e03d42f083a3059201b404180771ade029406f40838746028c2f082c900da35bc03bc469077101b614d80bf05e6076c1208beb178d00fe07a803e80b7178c234403f87d20e8c1fc84130d1637ac01f8840804b0094077802501ea243c1f4802500b60fe41d1841300da1a3430e810880db0fa402d83f90746104c3458deb0036009407a8001017213d402ec05d070e1a446ee88cc80b7009407a8003154101460998fa6804b009407b801b00020fa400182c9115e0fe41d18413010617842058e1d0d9a176427384e100a2252402d80051039014604985290002000c45785e105420fa41d183f908261a34300805100da01dc5f5801d0e9e084426985bc80ef0ee41508c3b00ee36142b9816107fd016e02d880c81070fa40018001115e0e8c1fc84130d162074002885717b6020a036c43300d9020e6f588bd10ca3e4c45d40658546169c2ef8517062a09cc265812c8037006c000800300ca221404180ef1f1202e2041c88501de29341f480a71215019607180f50036) (q (ReplayFast.packedGroup 6 0x3c15585a507e60e5c02c808706a206bc0398a9e807f011c01f8b0a80e701cc01c80951d1606c406d40738556067c0cd84cd04fe020a01fc081080a01cc44c88a5117221544318557007d01ce1cb808707e6020420282b7001e16941a88073020a00e404a8e8b01b606c45218afb051e35fc283801680e7003c155819f0336133413f808300e62c3a041c5ef0b6e155c22680b2810322d41cb8087069a2bf203ec3a5112101e6520807b1485003e007892f154d01de077888280c72aac58e86210cee19d41f9806309862a5453e8051151101d65ae8aaa80db100c54a8a7d075a11aa032c3a5085d003e0078ade80c70a9c648822480bb100c20040598b7e38642308072801f22d4007804981de24e2007c9cf0522003c15b805d161e01245dc8a6e8093003c15b805d161e0ab41f989cf00c6145c64881db048a01642618209141a0414024817d03d60c6c5e7406384262c3c20182b7139e0a4451f83411afe172c0cc8afd0cae196c26c80990a9a18ec323863900c62f847038987187e049c0e68167018a041c19681f280c72c3c20182910b960adc6bf865505c2184c23b86d90ac6066404d809f0cae0d042d180d50fde159c5068af900de076457b8ac30a6e02241d686bd082201841e4405d8bbe2e847cb8643147e2bdc06e834f0a020fb4044816d15f9016e32689bf042d01660ed8517048a07a43b9405187da0d141d68197078e0572007c00f008f24e4022c0ef116900de52a8b1d158d003e0078b0b14de02844e78291056e0b6c45a86590c3a2bdc1d78261019d00661cb8087076a033a007c00f05ae17bc5858af7116a0ebc1dd8ac300762d4a007c019056e102c4e78b0b147e0a4442882a703b60b6c57e86550cae196445a82211c3612542ab863f0c7618741f98a0d00f22bdc2e1804902fa0ebc07483db001d006616b80e503ce006401b80f6806700cc2ec4019808a006415b828f05b619543258e5d0a520a345374019856e0a3c16d86550db201140f380d5065608dc00c404585ae079c02280370175011602382210089011e02381e705ae00dc45a40498392273a023ca0d1616102c022855715ee00fe15b828f05b6195c32385070626022401f845703e501161a08afc807f0adc14782db0cb2180430e86570cee141c1898089075e02347bd803f05fa034c067857508e2072c022837c807f0adc16e86590c3a195c32386550c7e02241d781ef019e09a40ea8099001d00de2f78124803328344e78a3f003229ba016c5df0059006e2ef801a805b0b4c03e83cb1f4217642718058804b03fc0ef402183023e4200dc2730556087c03a840f04ee006c2e082670b79006e1e684cb081a16ec02c84fe800b2d0c00284ac80330ad40eb804703d5005e6fe81f2802309dc01b400b87da0be4261832906d9001615584cd08b6170a001c0d7055207ea000c00b002e004403b8063000a0004001801907460fe45d080ef013a006c0108397010e063c067891f122e186c298867d06f100861d1890701062a3200dca4b11f609841ef40199742296c56c80ef076624642128ddc8023005c00280010006004400c82a501de006c1fc83a30102038401080fb124237741ef83e50dc1008653080eb11f5006e56d8a5b150e246412f82930169006607688ab00220004012889f00321a543018001061621fa008c011002e002c164805a802300140008003002200b401f804901de02941d1801b077e0fac650802115cd012653083eb01de006a01fcadb14b62b641f583b31bba023a016c0f5002300040018011112e009445580190d2a180c344864b113a017443f402580020014436401b80321a2436c83a307f20144012808105260384057401181e622ac0018001000a004452d8ad90766377400d4017800a002c0008003002e00b4077803f0bbe03cc1ee8529112e217c436887f014a06247df8dee807f005c01680ef000a0004001806d112e217c43681d710fe0acc0c4865500ca2272016c017000a002c0008003017e00b415683f301ea01242ef803f074602746b7836b1ad101260008005000600fc1d1809d0092286c4758a37010700841df8ddc8093012407083411afe23ec48f865503ae01963258b9c8093241c52580ab151900fe52d891914662a1c05083fd051e0662016c0050006000401f83f9005a205201fca5b123228cc0248acc802f005c07788ab002e001400080ed00321a5430180f310fe00fc185886c802f019400280030002005c1d1809301ea02040708082813b029405188fa8127286c47584a51471020e1d183f906820a3c650827481030344483401795b6296c48c8a33052e02841fe8199002d01960028001000622ac44b8011874620546ee886c800b0204031800500ee035c0058001000600445d0891d0452169c56b80651bea020c1f389fb04aa26ea041c0a307fa104c23e8689056e19f454289931641019603280828023000448e800503b601dc152800b0006024c2a3832305d2091402b80bd1d1a00445c885110151024e1fe806300160004001809309ea020c36c868918e20062049cadb150e040456c406381ea01da002c063000a1102007c2cf0bba1acc11f400580c60f9c0018001000a003c54283411461020e6cc8cbb0879018e0018001000a003c00c86890db2018a007ca87123228cc15b83fd010635fa002c00500ee) (ReplayFast.packedGroup 6 0xa201ac02d004600c402a801b04ca0062008c2a501ae076c1678cb31c36155c24a85f70be208e42478035097e015c0a584830022082200ac02d0062002400a8022800b00cc0168031004a001401c800e800b00b401180050062003412280090506004a002c005005a008a002c003006200f41158005048a0054004400585ae001201ec03d001200c400ac015002500f6019802500620a4c00182d7064617c44288e1b004d00a60168029007200ee01980248073008c15b8c7d002500de1438012806b06e42fb402b8056007c26a81c71b1900ce07780168063000c014402f9b2a37540da8d42802304541b9400180020042001c001000500b6000892e805700045d9402980022c32013c00115f90096000893880470004553401f8002273a00ec001130d006e0008a0c8033000456f4017800222d2009c00115ed003e0008b0a801b0004587400b80022b0a004c001147d001e1368f0e800b0b3c1764003808a001c00785a50006010c007800301ea0014003800b002e00240d6805f049e11a408b80bf0f5e09dc1c080910026051c6af8d5d1a6e33cc0d4895c8013001c00280030016003407a8008801b003c00b8b6105560074164804f001a2cac59f8179077200640288157118e26244bf811f130100661dc8a7112ce01940ab40178556093403882e48017000c07a80050bca1784004ca6f002e24e2001c00f000e0024001817f01ee0fcc3218dff0611000e07b8009000a24e40078007072e20ec00185ef01ae05fc0c9806905620aac70181a50016018c527400b872e20ec00184cb010e05fc6ff8a6f0142002c5878bb9019a2c7412e86230c9a085c0ac898680170e5c41d800306e201740d1809680130014003800f0012006428b800b0c86006c00f400b8012006400285df0016007e40d801114de2a9c1b884031171002e00c80090022001449c8397010e001c2ef8a6f00c60b7c1b886550cae100c36c86750cee2b8457d800b006d006600c8009000a095c0088da8803303dc2f780090022003c0038005154e0b7c32c861d0032026404287ae8013001c00781650011005e45b807b117100260078007000a005c07b810f072e00247cb8643011607042658195009a007c0254017802e03da00fc13d1f0d005e1da801f000e003c098810f0382060c21b8005072e065422180170116002402584cd04f200ec011804102ea1aec02b813d005600941dc8d5919ea34ac6738d6d08aa0a7a00fc007001e04c408781c1030610dc0028397032a110c0458009009609e401d801f0047102c0b140178132005a00fc041001e001c0878151000a062c0ba86bb00ae00f400b8d6119e217cc6ab4017801e001403787ae800b003c013892f000e076c00782ab000a092c28b824502362f0c4a58017062a190c14280910996004c029859d0e8e08ea00bc01701ed00460088aa6802f001449c800f000e076c122894b0a2e0d7c2658053098600ec12585670426079c0c58aa70b5a00446d38da31a5e367c16f84f308a600c432a850d0db21ad435c8d991d8e1844035841d00ce2f5a008ca0d0396261a002c005002203dc00381e7001e062c1cb8139088600ec1008f4d1b7634c46c08031066218ac308806b00ce3502008c5ef000b001407b400d87a20f5c019827a800b001c00782ab07e600ec02c80d7001e0b3c0ed839704160aac4a780090302022c011800d0282133409c83f303ce062c041840b0772001401a820d1a8a34cc6e98d8300ce00bc22b86a9021900361f9835f019208042aa81450bed001e49780070022289400f800f02fe005c527803f155603dc36e82d1153e00340dd401f801e03bc03f890d149e007c016806d1555007e007807f149e03bc4868f8900e9004600888630022003c003801710e605fc07b82d10376049c5b782ae802f009c0074011800e005c007802d072e05fc0e08039034a048c077807f0ed60aac7018011003e23bc52180a1163a18945dc862309b2097402d401f801e05fc0e08105072e021c14781d703da191c10d4011805a1dac0bf8a1d11fe29cc147801f05b60d0409b865514ce103460180fd0021005e007800702fe070408280ef00fe1dac1cb8087005200fc2218501002e01e4477403f9f12003a014c0d70556287414782db002e195c2808647088607b40ea81fa800f2a9c51f88b5007e01240078397010e0fcc147840f008e018403985a30052001a030ca0f1772279a023c061008d01ce00783f3081e2c3a028c07d085d012645a80ef1272003c1cb8087007e1da4024835f0a02005c082819e8093003c01f80ef072e10d4712805104a60d04024800f007e03bc1cb84351c4a0d44587806f880a133407f83bb1f720e3418e835880931ebc1dc842f1acd005e147801705b500fe0248073009200fc45a8061857203bc1cb891b11de021c6bf86570cea19dc492800b12290126553803f01ca012407b8397010e084c51f8a0d000f0a3c3f782c3080603542b385a31afe0d040cc85cb0caa195c04f809b09ba1b6417085630c262bdc03781b3158609ac1d681d9082214dc0308006809322d4024803f001e2a9c028c8b50b8a17bc2218f97099a0fcc06b8a3f16162ff4190865515fa05541a48362808f24ec07788b8807f00fc2468b0e801701441d6800a807f00fc55589f3008e01ce03b890c808f0afc441840b1552))) (q (ReplayFast.packedGroup 3 0x8c159803101de007c0098c7d001e094400380010ca9001e01880050941000600c801d000a0cac01182b3006231f40078545004a028420382930b4218fc7d284790036000409480e71ab609a474c81b709b217740bb8007001639c42cb83ad05f200ba00fc03100460014195801f04a2003c0858012803f00141958003003a095c7d28479003604a401540158046004600b8031052621440084005802a005c002801181de0092002c02d01ca03dc01680230052003c0188293000a214401340058062004c1f7802d00460a4c0018005002200342a68055003618a401a85b3003e130c3758021000e089c79740298006) (q (ReplayFast.packedGroup 2 0xc4011800506560c2c003803100460a4c002832b0b42000c32a86570cb21b646f5861d006600940508e5b077a14e400d80e703aa004c00b82a50016033c04388f880170eb400540078062008c1498005000e0caa000c0090062008c1498005065600540138001000f00345dc803a800300ec78080050656) (ReplayFast.packedGroup 0 0x310002001401b832a800300b400480230002000c00880268007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23188 : (runProg 6 (evenMask 217) (s23188,get4 s23188 0) p23188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h56 h64 h72 h76 h80 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23188 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4720 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1349,(R Z5558 u102 102),Z1349,Z1349⟩,⟨(R u45 Z2395 45),Z6376,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3333⟩,⟨⟨(R u65 Z441 65),(R Z5142 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),(R Z5715 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2591 49),Z6534,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3722⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5254 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5856 u112 112),Z1735,Z1735⟩,⟨Z2946,(R (R Z6819 u68 68) u88 88),Z2946,Z2946⟩,(R (R Z4170 u14 14) u112 112)⟩,⟨⟨(R u93 Z1076 93),(R Z5403 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2224,(R Z6084 u70 70),Z2224,Z2224⟩,⟨Z3085,(R (R Z7521 u28 28) u64 64),Z3085,Z3085⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5071 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1386,(R Z5598 u100 100),Z1386,Z1386⟩,⟨(R u49 Z2498 49),Z6414,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3462⟩,⟨⟨(R u12 Z518 12),(R (R Z5164 u14 14) u102 102),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1530 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2652,Z6578,Z2652,Z2652⟩,Z3793⟩,⟨⟨Z932,(R Z5283 u102 102),Z932,Z932⟩,⟨(R Z1815 u100 100),(R Z5962 u68 68),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2995 u106 106),(R Z6853 u68 68),(R Z2995 u106 106),(R Z2995 u106 106)⟩,Z4212⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5436 u106 106),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2248,(R Z6150 u71 71),Z2248,Z2248⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7636 u28 28) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R (R Z4538 u56 56) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5098 u14 14) u56 56) u120 120),Z88,Z88⟩,⟨Z1440,(R Z5644 u112 112),Z1440,Z1440⟩,⟨(R u113 Z2519 113),(R Z6456 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3545⟩,⟨⟨(R Z563 u76 76),(R Z5191 u14 14),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1568 29),(R Z5776 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2731,Z6648,Z2731,Z2731⟩,Z3855⟩,⟨⟨Z980,(R (R Z5309 u56 56) u120 120),Z980,Z980⟩,⟨Z1943,(R Z6004 u68 68),Z1943,Z1943⟩,⟨Z3029,(R (R (R Z7127 u28 28) u64 64) u71 71),Z3029,Z3029⟩,Z4257⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R Z5479 u102 102),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u45 Z2299 45),Z6208,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R Z7712 u28 28),Z3208,Z3208⟩,(R Z4586 u100 100)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5121 u14 14),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u29 Z1472 29),(R Z5678 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2553 113),(R Z6494 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨(R u80 Z713 80),Z5232,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5810 u102 102) u112 112),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u103 Z2827 103),Z6678,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3886⟩,⟨⟨Z1002,Z5339,Z1002,Z1002⟩,⟨Z2152,(R Z6038 u70 70),Z2152,Z2152⟩,⟨Z3049,(R Z7333 u88 88),Z3049,Z3049⟩,Z4374⟩,⟨⟨(R u93 Z1292 93),Z5520,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2326 109),Z6270,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,(R Z7786 u64 64),Z3294,Z3294⟩,(R Z4666 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5057 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1355,Z5575,Z1355,Z1355⟩,⟨(R u109 Z2421 109),Z6386,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3352⟩,⟨⟨(R u12 Z475 12),(R Z5146 u14 14),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1498 93),(R (R Z5720 u102 102) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2605 113),Z6546,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3758⟩,⟨⟨Z906,(R Z5261 u106 106),Z906,Z906⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5860,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2965,(R (R Z6829 u28 28) u68 68),Z2965,Z2965⟩,(R Z4178 u14 14)⟩,⟨⟨Z1091,(R Z5409 u112 112),Z1091,Z1091⟩,⟨Z2236,(R (R Z6098 u64 64) u70 70),Z2236,Z2236⟩,⟨Z3089,(R Z7571 u88 88),Z3089,Z3089⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5075 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1395,Z5606,Z1395,Z1395⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨Z525,(R (R Z5175 u14 14) u106 106),Z525,Z525⟩,⟨(R u93 Z1534 93),(R Z5744 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2669,Z6586,Z2669,Z2669⟩,Z3800⟩,⟨⟨Z941,(R Z5295 u106 106),Z941,Z941⟩,⟨Z1826,(R Z5974 u68 68),Z1826,Z1826⟩,⟨Z2999,(R (R Z6873 u64 64) u68 68),Z2999,Z2999⟩,(R Z4226 u106 106)⟩,⟨⟨Z1154,(R Z5445 u102 102),Z1154,Z1154⟩,⟨Z2254,(R (R Z6168 u64 64) u71 71),Z2254,Z2254⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5103 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1446,(R (R Z5649 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u49 Z2524 49),(R Z6468 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3566⟩,⟨⟨(R u12 Z574 12),(R (R Z5204 u56 56) u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1583 93),(R Z5786 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2757 u56 56),Z6654,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3866⟩,⟨⟨Z984,Z5313,Z984,Z984⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6012 u68 68),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z3033,(R (R Z7157 u64 64) u71 71),Z3033,Z3033⟩,Z4316⟩,⟨⟨Z1203,Z5496,Z1203,Z1203⟩,⟨(R u45 Z2312 45),Z6218,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3234 u64 64),(R (R Z7731 u28 28) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R Z5126 u14 14),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u29 Z1477 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2557 113),(R Z6506 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),(R Z5237 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5815 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2831,(R Z6700 u64 64),Z2831,Z2831⟩,(R Z4134 u14 14)⟩,⟨⟨Z1017,(R (R Z5359 u56 56) u120 120),Z1017,Z1017⟩,⟨Z2159,(R Z6052 u70 70),Z2159,Z2159⟩,⟨Z3054,(R (R Z7352 u28 28) u64 64),Z3054,Z3054⟩,(R Z4381 u100 100)⟩,⟨⟨Z1316,(R (R Z5528 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u45 Z2331 45),(R Z6292 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3312 u120 120),(R Z4674 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5061 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1359,(R (R Z5581 u56 56) u120 120),Z1359,Z1359⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6398 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3375⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R (R Z5153 u14 14) u56 56) u100 100) u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1502 29),(R Z5724 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2615 113),Z6554,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3762⟩,⟨⟨Z921,Z5266,Z921,Z921⟩,⟨Z1765,(R (R Z5869 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2976,(R (R (R Z6838 u28 28) u64 64) u68 68),Z2976,Z2976⟩,(R Z4188 u14 14)⟩,⟨⟨Z1111,Z5418,Z1111,Z1111⟩,⟨Z2240,(R (R Z6122 u71 71) u88 88),Z2240,Z2240⟩,⟨Z3094,(R (R Z7577 u64 64) u88 88),Z3094,Z3094⟩,Z4506⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5087 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1404,(R (R Z5618 u102 102) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3500⟩,⟨⟨Z554,(R Z5180 u14 14),Z554,Z554⟩,⟨Z1553,(R (R Z5749 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2678 u100 100),Z6596,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3825⟩,⟨⟨Z962,(R (R Z5299 u56 56) u120 120),Z962,Z962⟩,⟨Z1833,(R (R Z5984 u68 68) u88 88),Z1833,Z1833⟩,⟨Z3009,(R (R (R Z6991 u28 28) u64 64) u70 70),Z3009,Z3009⟩,(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z1161,(R (R Z5460 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u12 Z2260 12),Z6184,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3181 u64 64),(R Z7667 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4563 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5108 u14 14) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1454,(R (R Z5659 u56 56) u120 120),Z1454,Z1454⟩,⟨(R u49 Z2529 49),(R Z6476 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z5216,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1593 93),(R (R Z5799 u102 102) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2782 u120 120),Z6662,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3875⟩,⟨⟨Z989,Z5321,Z989,Z989⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z6020 u68 68),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z3038,(R (R Z7247 u28 28) u64 64),Z3038,Z3038⟩,(R Z4334 u102 102)⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z5505 u56 56) u120 120),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2317 109),Z6242,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3245,(R Z7740 u64 64),Z3245,Z3245⟩,(R Z4620 u102 102)⟩⟩,⟨⟨⟨Z317,(R Z5132 u14 14),Z317,Z317⟩,⟨(R u93 Z1486 93),(R Z5699 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2577 49),(R Z6514 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3651⟩,⟨⟨(R u80 Z806 80),(R (R Z5243 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5840 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2893,(R (R Z6767 u68 68) u88 88),Z2893,Z2893⟩,(R Z4146 u14 14)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z5375 u100 100) u106 106),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2197,(R (R Z6060 u28 28) u70 70),Z2197,Z2197⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7391 u64 64),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,(R (R Z4406 u56 56) u120 120)⟩,⟨⟨(R Z1331 u28 28),(R Z5535 u106 106),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u45 Z2337 45),(R Z6356 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3316 u112 112) u120 120),(R (R (R Z4695 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5067 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1382 u28 28),Z5586,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6406 u28 28),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3386⟩,⟨⟨Z512,(R (R (R Z5160 u14 14) u102 102) u112 112),Z512,Z512⟩,⟨(R u29 Z1509 29),(R Z5735 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2648,(R Z6566 u64 64),Z2648,Z2648⟩,Z3767⟩,⟨⟨Z927,(R Z5279 u102 102),Z927,Z927⟩,⟨Z1789,(R (R Z5954 u68 68) u70 70),Z1789,Z1789⟩,⟨Z2987,(R Z6846 u68 68),Z2987,Z2987⟩,Z4204⟩,⟨⟨Z1139,(R (R Z5427 u56 56) u120 120),Z1139,Z1139⟩,⟨Z2244,(R Z6132 u71 71),Z2244,Z2244⟩,⟨Z3098,Z7614,Z3098,Z3098⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5091 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1409,(R Z5623 u102 102),Z1409,Z1409⟩,⟨(R u113 Z2515 113),(R Z6448 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3512⟩,⟨⟨Z558,(R (R Z5186 u14 14) u112 112),Z558,Z558⟩,⟨(R u29 Z1557 29),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2708 113),Z6632,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3845⟩,⟨⟨Z970,(R (R (R Z5303 u56 56) u112 112) u120 120),Z970,Z970⟩,⟨(R Z1840 u40 40),(R Z5992 u68 68),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z3024,(R Z7100 u71 71),Z3024,Z3024⟩,Z4246⟩,⟨⟨Z1187,(R Z5467 u100 100),Z1187,Z1187⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6194,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3198,(R Z7690 u28 28),Z3198,Z3198⟩,(R (R (R Z4574 u56 56) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5112 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1465 u76 76),(R (R Z5673 u102 102) u106 106),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2549 113),(R Z6486 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3616⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5223,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5804 u102 102),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2787,(R Z6670 u64 64),Z2787,Z2787⟩,Z3880⟩,⟨⟨Z995,(R Z5330 u100 100),Z995,Z995⟩,⟨(R u109 Z2122 109),(R (R Z6028 u64 64) u68 68),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,Z7313,Z3045,Z3045⟩,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u29 Z1261 29),(R Z5512 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2322 109),(R Z6252 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,(R Z7758 u64 64),Z3260,Z3260⟩,(R (R Z4656 u106 106) u112 112)⟩⟩,⟨⟨⟨Z406,(R Z5136 u14 14),Z406,Z406⟩,⟨(R u93 Z1490 93),(R (R Z5704 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),(R Z6524 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5248 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R (R Z5844 u106 106) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2928 113),(R (R Z6795 u28 28) u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4162 u14 14) u106 106)⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5380 u100 100),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2212,(R Z6074 u70 70),Z2212,Z2212⟩,⟨Z3080,(R (R Z7501 u28 28) u88 88),Z3080,Z3080⟩,(R Z4442 u106 106)⟩,⟨⟨Z1342,(R (R Z5544 u100 100) u106 106),Z1342,Z1342⟩,⟨(R u45 Z2383 45),Z6364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3320,(R Z4706 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4722,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1350,(R (R (R Z5568 u56 56) u106 106) u120 120),Z1350,Z1350⟩,⟨(R u45 Z2398 45),Z6378,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3339⟩,⟨⟨(R u65 Z446 65),(R (R Z5143 u14 14) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z5716 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2602 113),Z6536,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5255,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R (R Z5857 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2958,(R (R Z6820 u68 68) u88 88),Z2958,Z2958⟩,(R (R (R Z4174 u14 14) u56 56) u120 120)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2225,(R Z6086 u70 70),Z2225,Z2225⟩,⟨Z3086,Z7546,Z3086,Z3086⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5072 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1388,(R Z5599 u102 102),Z1388,Z1388⟩,⟨(R u49 Z2503 49),Z6416,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3463⟩,⟨⟨(R u12 Z519 12),(R (R Z5172 u14 14) u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1531 93),Z5740,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2653 u56 56),Z6580,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3794⟩,⟨⟨Z933,(R Z5284 u102 102),Z933,Z933⟩,⟨Z1820,(R Z5964 u68 68),Z1820,Z1820⟩,⟨(R Z2996 u106 106),(R (R Z6855 u64 64) u68 68),(R Z2996 u106 106),(R Z2996 u106 106)⟩,(R Z4213 u100 100)⟩,⟨⟨(R Z1146 u70 70),Z5437,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u12 Z2249 12),(R Z6154 u71 71),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7638 u28 28) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5099 u14 14),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1441,(R Z5646 u112 112),Z1441,Z1441⟩,⟨(R u113 Z2521 113),(R Z6458 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3546⟩,⟨⟨Z564,(R Z5192 u14 14),Z564,Z564⟩,⟨(R u29 Z1569 29),(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2734,(R Z6649 u64 64),Z2734,Z2734⟩,Z3856⟩,⟨⟨Z981,Z5310,Z981,Z981⟩,⟨(R Z1945 u40 40),(R Z6006 u68 68),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3030,(R Z7130 u71 71),Z3030,Z3030⟩,(R Z4274 u100 100)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z5480 u102 102),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u45 Z2302 45),Z6210,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3209,(R (R Z7717 u28 28) u64 64),Z3209,Z3209⟩,(R (R Z4595 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5122 u14 14) u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1473 29),(R Z5679 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2554 113),(R Z6496 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨(R Z722 u70 70),Z5233,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u80 Z1651 80),(R (R (R Z5811 u56 56) u102 102) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2828,Z6682,Z2828,Z2828⟩,Z3950⟩,⟨⟨Z1005,(R Z5342 u100 100),Z1005,Z1005⟩,⟨Z2156,(R Z6046 u70 70),Z2156,Z2156⟩,⟨Z3050,(R Z7340 u88 88),Z3050,Z3050⟩,Z4376⟩,⟨⟨(R u93 Z1293 93),(R Z5522 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2328 109),Z6272,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3297,(R Z7826 u64 64),Z3297,Z3297⟩,(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5058 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1356,Z5576,Z1356,Z1356⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6388,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3353⟩,⟨⟨Z491,(R Z5147 u14 14),Z491,Z491⟩,⟨(R u93 Z1499 93),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2612 113),Z6548,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3759⟩,⟨⟨Z907,Z5262,Z907,Z907⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5863 u56 56) u112 112) u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2967,(R (R Z6830 u28 28) u68 68),Z2967,Z2967⟩,(R Z4182 u14 14)⟩,⟨⟨Z1095,(R (R Z5412 u56 56) u120 120),Z1095,Z1095⟩,⟨Z2237,(R (R Z6100 u64 64) u70 70),Z2237,Z2237⟩,⟨Z3090,(R Z7572 u88 88),Z3090,Z3090⟩,(R Z4494 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5077 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1396,Z5607,Z1396,Z1396⟩,⟨(R u113 Z2508 113),Z6430,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩,⟨⟨Z531,(R (R Z5176 u14 14) u106 106),Z531,Z531⟩,⟨(R u93 Z1535 93),(R Z5746 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2675 u100 100) u120 120),Z6588,(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3816⟩,⟨⟨Z957,(R Z5296 u106 106),Z957,Z957⟩,⟨Z1827,(R Z5978 u68 68),Z1827,Z1827⟩,⟨Z3000,(R Z6925 u70 70),Z3000,Z3000⟩,(R Z4228 u106 106)⟩,⟨⟨Z1155,Z5448,Z1155,Z1155⟩,⟨(R u12 Z2255 12),Z6172,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7643 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5104 u14 14),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1448,(R Z5654 u102 102),Z1448,Z1448⟩,⟨(R u49 Z2525 49),(R Z6470 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3572⟩,⟨⟨(R u12 Z580 12),Z5207,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1590 93),(R Z5787 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2769,Z6656,Z2769,Z2769⟩,Z3868⟩,⟨⟨Z985,Z5314,Z985,Z985⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z6014 u68 68),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z3034,(R (R Z7169 u64 64) u71 71),Z3034,Z3034⟩,Z4318⟩,⟨⟨Z1206,Z5497,Z1206,Z1206⟩,⟨(R u109 Z2313 109),Z6228,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3235 u64 64),(R (R Z7732 u28 28) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z5127 u14 14),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1483 29),Z5695,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2558 113),(R Z6508 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3644⟩,⟨⟨(R Z748 u16 16),(R Z5238 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5816 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u103 Z2832 103),Z6704,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4136 u14 14)⟩,⟨⟨Z1019,Z5362,Z1019,Z1019⟩,⟨Z2160,(R (R Z6054 u70 70) u88 88),Z2160,Z2160⟩,⟨Z3055,(R Z7361 u64 64),Z3055,Z3055⟩,(R Z4382 u100 100)⟩,⟨⟨Z1327,Z5530,Z1327,Z1327⟩,⟨(R u45 Z2332 45),Z6350,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3313 u112 112),(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5062 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1360,(R (R Z5582 u56 56) u120 120),Z1360,Z1360⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6400 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3382⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5156 u14 14) u100 100),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1504 29),(R Z5732 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2616 113),Z6556,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩,⟨⟨Z923,Z5267,Z923,Z923⟩,⟨(R Z1786 u39 39),(R (R Z5870 u56 56) u120 120),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2979,(R Z6839 u68 68),Z2979,Z2979⟩,Z4194⟩,⟨⟨Z1114,Z5419,Z1114,Z1114⟩,⟨Z2241,(R (R Z6126 u28 28) u71 71),Z2241,Z2241⟩,⟨Z3095,(R (R Z7587 u28 28) u64 64),Z3095,Z3095⟩,(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5088 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1406,(R Z5619 u102 102),Z1406,Z1406⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨Z555,(R Z5181 u14 14),Z555,Z555⟩,⟨(R u29 Z1554 29),Z5751,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2679 u100 100) u120 120),(R Z6598 u64 64),(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,Z3830⟩,⟨⟨Z967,Z5300,Z967,Z967⟩,⟨Z1834,(R (R Z5986 u28 28) u68 68),Z1834,Z1834⟩,⟨Z3018,(R Z7016 u70 70),Z3018,Z3018⟩,(R (R Z4239 u56 56) u120 120)⟩,⟨⟨Z1164,Z5463,Z1164,Z1164⟩,⟨(R u12 Z2261 12),(R Z6186 u88 88),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3182 u64 64),(R Z7669 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4564 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5109 u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1462 u76 76),Z5661,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u49 Z2530 49),(R Z6478 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3613⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5218 u56 56) u120 120),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1594 93),(R (R Z5800 u102 102) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6664,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3876⟩,⟨⟨Z990,(R (R Z5323 u56 56) u120 120),Z990,Z990⟩,⟨Z2083,(R Z6022 u68 68),Z2083,Z2083⟩,⟨Z3042,(R Z7277 u64 64),Z3042,Z3042⟩,(R Z4336 u102 102)⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z5507,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3254,Z7748,Z3254,Z3254⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z5133 u14 14) u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),(R Z5701 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2578 49),(R Z6516 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3656⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5244,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5841 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2895 49),(R (R Z6768 u28 28) u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4148 u14 14)⟩,⟨⟨(R Z1037 u88 88),(R Z5376 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2198,(R Z6062 u70 70),Z2198,Z2198⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7489 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩,(R (R Z4408 u56 56) u120 120)⟩,⟨⟨(R Z1333 u28 28),(R Z5537 u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2365 109),(R Z6358 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3317,(R (R (R Z4696 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5068 u14 14) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1383 u28 28),(R Z5589 u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2490 49),(R Z6408 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3432⟩,⟨⟨(R u12 Z513 12),(R (R (R (R Z5161 u14 14) u56 56) u102 102) u120 120),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1527 93),(R Z5736 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2649 u56 56),(R Z6568 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3769⟩,⟨⟨Z929,(R (R Z5280 u102 102) u112 112),Z929,Z929⟩,⟨(R Z1791 u39 39),(R (R Z5956 u68 68) u70 70),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2990,(R (R Z6847 u64 64) u68 68),Z2990,Z2990⟩,Z4206⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5430,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2245,(R Z6134 u71 71),Z2245,Z2245⟩,⟨Z3099,(R Z7617 u64 64),Z3099,Z3099⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5093 u14 14) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1410,(R (R Z5639 u56 56) u120 120),Z1410,Z1410⟩,⟨(R u113 Z2516 113),(R (R Z6450 u28 28) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3528⟩,⟨⟨(R Z559 u76 76),(R (R (R Z5187 u14 14) u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5770 u56 56) u100 100) u106 106) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2713 113),Z6634,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3850⟩,⟨⟨Z971,(R Z5306 u112 112),Z971,Z971⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5994 u68 68),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z3025,(R (R Z7106 u64 64) u71 71),Z3025,Z3025⟩,Z4248⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R (R Z5474 u102 102) u106 106),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z6196,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3201,(R (R Z7696 u28 28) u64 64),Z3201,Z3201⟩,(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5113 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1468 29),(R Z5674 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2550 113),(R Z6488 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3617⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5228 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5805 u102 102),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2802,(R Z6672 u64 64),Z2802,Z2802⟩,Z3881⟩,⟨⟨Z996,Z5334,Z996,Z996⟩,⟨(R Z2133 u106 106),(R (R Z6030 u70 70) u71 71),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3046,(R Z7320 u88 88),Z3046,Z3046⟩,Z4358⟩,⟨⟨(R u93 Z1281 93),Z5515,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2323 109),Z6254,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,(R Z7762 u64 64),Z3261,Z3261⟩,(R (R (R Z4660 u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z5137 u14 14),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R (R Z5710 u100 100) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2588 49),(R Z6528 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3713⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5249 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1729,(R (R Z5846 u106 106) u112 112),Z1729,Z1729⟩,⟨(R u113 Z2933 113),(R (R Z6806 u68 68) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4164 u14 14) u106 106)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5381 u100 100),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2217,(R Z6078 u70 70),Z2217,Z2217⟩,⟨Z3082,(R Z7505 u88 88),Z3082,Z3082⟩,(R Z4450 u112 112)⟩,⟨⟨Z1346,(R (R Z5552 u102 102) u106 106),Z1346,Z1346⟩,⟨(R u45 Z2385 45),Z6366,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3323,(R (R Z4712 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4726,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1353,(R (R Z5573 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6382,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3341⟩,⟨⟨Z455,(R (R (R Z5144 u14 14) u56 56) u120 120),Z455,Z455⟩,⟨(R u93 Z1496 93),(R (R Z5718 u102 102) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2603 113),Z6542,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩,⟨⟨Z883,Z5257,Z883,Z883⟩,⟨Z1737,(R (R Z5858 u56 56) u120 120),Z1737,Z1737⟩,⟨Z2959,(R (R Z6823 u68 68) u88 88),Z2959,Z2959⟩,(R (R (R Z4175 u14 14) u56 56) u120 120)⟩,⟨⟨(R u93 Z1082 93),Z5406,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2230,(R Z6090 u70 70),Z2230,Z2230⟩,⟨Z3087,(R Z7551 u64 64),Z3087,Z3087⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨Z35,(R Z5073 u14 14),Z35,Z35⟩,⟨Z1391,(R Z5603 u112 112),Z1391,Z1391⟩,⟨(R u49 Z2505 49),Z6424,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨(R u12 Z522 12),(R (R (R Z5173 u14 14) u106 106) u112 112),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1532 93),Z5741,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2654 u56 56),Z6582,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3797⟩,⟨⟨Z934,(R (R Z5293 u106 106) u112 112),Z934,Z934⟩,⟨Z1821,(R Z5966 u68 68),Z1821,Z1821⟩,⟨(R Z2997 u106 106),(R Z6863 u68 68),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R Z4216 u100 100)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R (R Z5439 u56 56) u120 120),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u12 Z2252 12),(R Z6156 u71 71),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7640 u28 28) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5101 u14 14),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1443,(R (R Z5647 u56 56) u120 120),Z1443,Z1443⟩,⟨Z2522,(R Z6460 u88 88),Z2522,Z2522⟩,Z3547⟩,⟨⟨(R u12 Z567 12),Z5194,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1580 93),(R (R Z5780 u100 100) u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2742,(R Z6650 u64 64),Z2742,Z2742⟩,Z3860⟩,⟨⟨Z982,Z5311,Z982,Z982⟩,⟨(R Z1947 u40 40),(R Z6008 u68 68),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z3031,(R Z7152 u71 71),Z3031,Z3031⟩,(R (R Z4298 u56 56) u120 120)⟩,⟨⟨(R Z1200 u71 71),(R Z5494 u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u45 Z2304 45),Z6212,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3211,(R (R Z7722 u28 28) u64 64),Z3211,Z3211⟩,(R (R Z4596 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z5123 u14 14) u56 56) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1475 29),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2555 113),(R Z6498 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩,⟨⟨Z724,Z5234,Z724,Z724⟩,⟨(R Z1654 u88 88),(R (R (R Z5812 u56 56) u102 102) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u103 Z2829 103),(R Z6688 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4124 u14 14)⟩,⟨⟨Z1008,(R (R Z5348 u56 56) u120 120),Z1008,Z1008⟩,⟨Z2157,(R Z6048 u70 70),Z2157,Z2157⟩,⟨Z3051,(R Z7341 u88 88),Z3051,Z3051⟩,Z4378⟩,⟨⟨Z1304,(R Z5523 u102 102),Z1304,Z1304⟩,⟨Z2329,Z6274,Z2329,Z2329⟩,⟨Z3303,(R Z7832 u64 64),Z3303,Z3303⟩,(R Z4670 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5059 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1357,(R (R (R Z5577 u56 56) u112 112) u120 120),Z1357,Z1357⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6390,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3357⟩,⟨⟨Z502,(R (R (R Z5148 u14 14) u100 100) u102 102),Z502,Z502⟩,⟨Z1500,(R Z5722 u102 102),Z1500,Z1500⟩,⟨(R u113 Z2613 113),Z6550,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3760⟩,⟨⟨Z908,(R Z5263 u112 112),Z908,Z908⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5864 u56 56) u112 112) u120 120),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2968,(R (R Z6832 u28 28) u68 68),Z2968,Z2968⟩,(R Z4184 u14 14)⟩,⟨⟨Z1107,(R (R Z5413 u56 56) u120 120),Z1107,Z1107⟩,⟨Z2238,(R Z6114 u71 71),Z2238,Z2238⟩,⟨Z3092,(R Z7573 u88 88),Z3092,Z3092⟩,(R (R Z4498 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5081 u14 14) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1400,(R (R Z5610 u100 100) u106 106),Z1400,Z1400⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨Z550,(R (R Z5177 u14 14) u106 106),Z550,Z550⟩,⟨(R u93 Z1536 93),(R (R Z5747 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2676 u120 120),Z6590,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3818⟩,⟨⟨Z959,(R Z5297 u106 106),Z959,Z959⟩,⟨Z1828,(R Z5980 u68 68),Z1828,Z1828⟩,⟨Z3005,(R (R Z6931 u64 64) u70 70),Z3005,Z3005⟩,Z4232⟩,⟨⟨Z1158,(R (R Z5450 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u12 Z2257 12),Z6178,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3158,(R Z7646 u88 88),Z3158,Z3158⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5105 u14 14) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1450,Z5657,Z1450,Z1450⟩,⟨(R u49 Z2526 49),(R Z6472 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5211,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1591 93),(R (R Z5796 u102 102) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2778,Z6658,Z2778,Z2778⟩,Z3873⟩,⟨⟨Z986,(R Z5317 u100 100),Z986,Z986⟩,⟨(R u104 (R u103 Z2011 103) 104),(R Z6016 u68 68),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z3035,Z7224,Z3035,Z3035⟩,Z4322⟩,⟨⟨Z1212,Z5498,Z1212,Z1212⟩,⟨(R u109 Z2314 109),(R Z6232 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3242,Z7734,Z3242,Z3242⟩,(R (R (R Z4605 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5129 u14 14) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1484 93),Z5697,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2575,(R Z6510 u28 28),Z2575,Z2575⟩,Z3645⟩,⟨⟨(R Z776 u71 71),(R Z5240 u106 106),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5838 u106 106) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u103 Z2833 103),(R Z6708 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4142 u14 14)⟩,⟨⟨Z1024,(R (R Z5369 u56 56) u120 120),Z1024,Z1024⟩,⟨Z2162,(R (R Z6056 u70 70) u88 88),Z2162,Z2162⟩,⟨Z3060,Z7380,Z3060,Z3060⟩,(R Z4383 u100 100)⟩,⟨⟨(R Z1328 u28 28),Z5531,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2334 45),Z6352,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3314 u112 112) u120 120),(R (R Z4680 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5064 u14 14) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1380,(R (R Z5583 u56 56) u120 120),Z1380,Z1380⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6402 u88 88),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3384⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5158 u14 14) u102 102) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1505 29),(R (R Z5733 u106 106) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3764⟩,⟨⟨Z924,(R (R Z5272 u100 100) u112 112),Z924,Z924⟩,⟨(R Z1787 u39 39),(R (R Z5871 u56 56) u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2983,(R Z6841 u68 68),Z2983,Z2983⟩,Z4196⟩,⟨⟨Z1117,(R Z5422 u102 102),Z1117,Z1117⟩,⟨Z2242,(R (R Z6128 u28 28) u71 71),Z2242,Z2242⟩,⟨Z3096,Z7590,Z3096,Z3096⟩,(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5089 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1407,Z1407⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3505⟩,⟨⟨Z556,(R (R (R (R Z5183 u14 14) u56 56) u112 112) u120 120),Z556,Z556⟩,⟨(R u29 Z1555 29),Z5752,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z6600 u64 64),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,Z3842⟩,⟨⟨Z968,Z5301,Z968,Z968⟩,⟨Z1838,(R (R Z5988 u28 28) u68 68),Z1838,Z1838⟩,⟨Z3022,(R (R Z7021 u64 64) u70 70),Z3022,Z3022⟩,(R (R Z4240 u56 56) u120 120)⟩,⟨⟨Z1167,(R (R Z5464 u100 100) u102 102),Z1167,Z1167⟩,⟨(R u12 Z2262 12),(R Z6188 u88 88),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3183,(R (R Z7672 u64 64) u88 88),Z3183,Z3183⟩,(R Z4568 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5110 u14 14) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1463 u76 76),(R (R Z5667 u100 100) u112 112),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u49 Z2531 49),(R Z6482 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3614⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5221,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R (R Z5801 u102 102) u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2784 u102 102) u120 120),Z6666,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z3878⟩,⟨⟨Z992,Z5326,Z992,Z992⟩,⟨(R u45 Z2084 45),(R Z6024 u68 68),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3043,(R Z7286 u64 64),Z3043,Z3043⟩,(R Z4350 u112 112)⟩,⟨⟨Z1254,Z5508,Z1254,Z1254⟩,⟨(R u109 Z2320 109),(R Z6246 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,Z7750,Z3258,Z3258⟩,(R (R Z4654 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),(R (R (R Z5134 u14 14) u56 56) u120 120),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),(R (R Z5702 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2579 49),(R Z6518 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5245,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2921 113),(R Z6772 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4152 u14 14) u100 100)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R (R Z5378 u56 56) u100 100) u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2199,(R Z6066 u70 70),Z2199,Z2199⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7490 u28 28),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩,Z4410⟩,⟨⟨Z1335,(R (R Z5538 u56 56) u120 120),Z1335,Z1335⟩,⟨(R (R (R Z2381 u102 102) u106 106) u112 112),(R Z6360 u28 28),(R (R (R Z2381 u102 102) u106 106) u112 112),(R (R (R Z2381 u102 102) u106 106) u112 112)⟩,Z3318,(R Z4698 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5069 u14 14) u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1384 u28 28),(R Z5593 u112 112),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2496 49),Z6410,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3434⟩,⟨⟨(R u12 Z515 12),(R (R Z5162 u14 14) u102 102),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1528 93),(R Z5737 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2650 u56 56),Z6574,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3773⟩,⟨⟨Z930,(R (R (R Z5281 u56 56) u102 102) u120 120),Z930,Z930⟩,⟨(R u103 Z1808 103),(R (R Z5958 u68 68) u71 71),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2993 u106 106),(R Z6849 u68 68),(R Z2993 u106 106),(R Z2993 u106 106)⟩,Z4208⟩,⟨⟨(R Z1143 u88 88),Z5431,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u12 Z2246 12),(R Z6146 u71 71),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3100,(R Z7629 u64 64),Z3100,Z3100⟩,(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5095 u14 14) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1411,Z5642,Z1411,Z1411⟩,⟨(R u113 Z2517 113),(R (R Z6452 u28 28) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3531⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5188 u14 14) u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5771 u100 100) u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2714 113),Z6640,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3852⟩,⟨⟨Z972,(R (R Z5307 u56 56) u120 120),Z972,Z972⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5996 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z3026,(R (R Z7111 u71 71) u88 88),Z3026,Z3026⟩,Z4250⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z5477 u56 56) u102 102) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2297 45),Z6198,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3206,(R Z7698 u28 28),Z3206,Z3206⟩,(R Z4580 u100 100)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5116 u14 14),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u29 Z1469 29),(R (R (R Z5676 u56 56) u102 102) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2551 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5229,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5806 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2805,Z6674,Z2805,Z2805⟩,Z3883⟩,⟨⟨Z999,(R Z5335 u112 112),Z999,Z999⟩,⟨Z2150,(R Z6034 u70 70),Z2150,Z2150⟩,⟨Z3047,(R Z7321 u28 28),Z3047,Z3047⟩,Z4362⟩,⟨⟨(R u93 Z1286 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2324 109),Z6258,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,Z7776,Z3263,Z3263⟩,(R Z4662 u106 106)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5138 u14 14) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),(R (R Z5712 u100 100) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2589 49),(R (R Z6530 u28 28) u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5252,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,(R (R (R Z5853 u56 56) u112 112) u120 120),Z1730,Z1730⟩,⟨(R u113 Z2934 113),(R (R Z6807 u28 28) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4166 u14 14)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5386 u56 56) u102 102) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2220,(R Z6080 u70 70),Z2220,Z2220⟩,⟨Z3083,(R Z7506 u88 88),Z3083,Z3083⟩,Z4458⟩,⟨⟨Z1347,(R Z5556 u102 102),Z1347,Z1347⟩,⟨(R u45 Z2386 45),Z6368,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3325,(R (R Z4714 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1354,Z5574,Z1354,Z1354⟩,⟨(R u109 Z2420 109),Z6384,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3351⟩,⟨⟨Z459,(R Z5145 u14 14),Z459,Z459⟩,⟨(R u93 Z1497 93),(R Z5719 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2604 113),Z6544,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3756⟩,⟨⟨Z894,(R Z5259 u102 102),Z894,Z894⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5859 u56 56) u120 120),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨Z2962,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2962,Z2962⟩,(R (R (R Z4176 u14 14) u56 56) u120 120)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5408 u56 56) u112 112) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2235,(R Z6092 u70 70),Z2235,Z2235⟩,⟨Z3088,(R (R Z7567 u28 28) u88 88),Z3088,Z3088⟩,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5074 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1394,(R (R Z5604 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u113 Z2506 113),Z6426,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨Z524,(R (R (R (R Z5174 u14 14) u56 56) u106 106) u120 120),Z524,Z524⟩,⟨(R u93 Z1533 93),(R (R (R Z5743 u56 56) u112 112) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2663,Z6584,Z2663,Z2663⟩,Z3799⟩,⟨⟨Z936,(R (R (R Z5294 u56 56) u106 106) u120 120),Z936,Z936⟩,⟨Z1822,(R Z5968 u68 68),Z1822,Z1822⟩,⟨(R Z2998 u106 106),(R (R Z6868 u64 64) u68 68),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R Z4220 u102 102)⟩,⟨⟨Z1148,Z5443,Z1148,Z1148⟩,⟨Z2253,(R (R Z6166 u64 64) u71 71),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7641 u28 28) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5102 u14 14),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1444,(R (R Z5648 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u49 Z2523 49),(R Z6466 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3564⟩,⟨⟨(R u12 Z569 12),(R Z5203 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1581 93),(R (R Z5782 u100 100) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2754,(R Z6652 u64 64),Z2754,Z2754⟩,Z3861⟩,⟨⟨Z983,Z5312,Z983,Z983⟩,⟨(R Z1950 u40 40),(R Z6010 u68 68),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3032,(R Z7154 u71 71),Z3032,Z3032⟩,Z4314⟩,⟨⟨Z1202,(R (R Z5495 u56 56) u120 120),Z1202,Z1202⟩,⟨(R u45 Z2306 45),Z6214,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3232 u64 64),(R (R Z7729 u28 28) u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5125 u14 14),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1476 29),(R Z5693 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2556 113),(R Z6500 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨(R Z745 u16 16),Z5235,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1659,(R Z5814 u102 102),Z1659,Z1659⟩,⟨(R u103 Z2830 103),Z6694,(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R Z4130 u14 14)⟩,⟨⟨(R Z1010 u28 28),(R Z5358 u112 112),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z2158,(R Z6050 u70 70),Z2158,Z2158⟩,⟨Z3052,(R Z7346 u28 28),Z3052,Z3052⟩,Z4380⟩,⟨⟨Z1307,(R Z5527 u112 112),Z1307,Z1307⟩,⟨(R u45 Z2330 45),Z6278,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3311 u112 112) u120 120),(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5060 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1358,(R Z5580 u112 112),Z1358,Z1358⟩,⟨(R u109 Z2424 109),Z6392,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3359⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5150 u14 14) u100 100) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),(R Z5723 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2614 113),Z6552,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3761⟩,⟨⟨Z920,(R (R Z5264 u56 56) u120 120),Z920,Z920⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5865 u56 56) u112 112) u120 120),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2973,(R (R Z6833 u28 28) u68 68),Z2973,Z2973⟩,(R Z4186 u14 14)⟩,⟨⟨Z1108,(R (R Z5414 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2239,(R Z6118 u71 71),Z2239,Z2239⟩,⟨Z3093,(R Z7575 u88 88),Z3093,Z3093⟩,Z4502⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5084 u14 14) u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1401,(R Z5614 u100 100),Z1401,Z1401⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3498⟩,⟨⟨Z551,(R (R (R Z5179 u14 14) u56 56) u120 120),Z551,Z551⟩,⟨Z1552,(R (R Z5748 u56 56) u120 120),Z1552,Z1552⟩,⟨(R (R Z2677 u100 100) u120 120),Z6592,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3823⟩,⟨⟨Z960,(R Z5298 u112 112),Z960,Z960⟩,⟨Z1832,(R (R Z5982 u68 68) u88 88),Z1832,Z1832⟩,⟨Z3006,(R (R (R Z6971 u28 28) u70 70) u88 88),Z3006,Z3006⟩,(R Z4234 u112 112)⟩,⟨⟨Z1160,Z5458,Z1160,Z1160⟩,⟨(R u12 Z2258 12),Z6182,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3179 u64 64),(R Z7654 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5106 u14 14) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1452,(R Z5658 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2528 49),(R Z6474 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5213 u102 102),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),(R (R (R (R Z5798 u56 56) u102 102) u106 106) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6660,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3874⟩,⟨⟨Z988,(R Z5318 u102 102),Z988,Z988⟩,⟨(R u103 Z2015 103),(R Z6018 u68 68),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3037,(R (R Z7227 u28 28) u88 88),Z3037,Z3037⟩,(R Z4332 u100 100)⟩,⟨⟨(R Z1222 u8 8),(R (R (R Z5499 u56 56) u112 112) u120 120),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2316 109),Z6238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3244,Z7735,Z3244,Z3244⟩,(R (R (R Z4608 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z314,(R (R Z5131 u14 14) u106 106),Z314,Z314⟩,⟨(R u93 Z1485 93),(R (R (R Z5698 u56 56) u112 112) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2576 49),(R Z6512 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3649⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5242 u112 112),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5839 u56 56) u106 106) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2835 u120 120),(R Z6712 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4144 u14 14)⟩,⟨⟨Z1030,Z5371,Z1030,Z1030⟩,⟨Z2189,(R (R Z6058 u28 28) u70 70),Z2189,Z2189⟩,⟨Z3066,(R Z7382 u64 64),Z3066,Z3066⟩,(R Z4402 u112 112)⟩,⟨⟨(R Z1330 u28 28),(R Z5533 u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2335 45),(R Z6354 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3315 u112 112) u120 120),(R (R (R Z4693 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5066 u14 14) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1381 u28 28),Z5585,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6404 u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3385⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5159 u14 14) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1507 29),(R (R (R Z5734 u56 56) u106 106) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2628,Z6564,Z2628,Z2628⟩,Z3765⟩,⟨⟨Z926,(R (R Z5278 u102 102) u106 106),Z926,Z926⟩,⟨(R Z1788 u39 39),Z5872,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2985,(R Z6842 u68 68),Z2985,Z2985⟩,Z4202⟩,⟨⟨Z1128,Z5425,Z1128,Z1128⟩,⟨Z2243,(R Z6130 u71 71),Z2243,Z2243⟩,⟨Z3097,Z7612,Z3097,Z3097⟩,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5090 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,(R Z5622 u102 102),Z1408,Z1408⟩,⟨(R u113 Z2514 113),(R Z6446 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3506⟩,⟨⟨Z557,(R (R Z5184 u14 14) u112 112),Z557,Z557⟩,⟨(R u29 Z1556 29),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3843⟩,⟨⟨Z969,Z5302,Z969,Z969⟩,⟨(R Z1839 u40 40),(R Z5990 u68 68),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z3023,(R (R Z7057 u28 28) u71 71),Z3023,Z3023⟩,Z4242⟩,⟨⟨Z1170,(R (R Z5466 u100 100) u106 106),Z1170,Z1170⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R Z6192 u28 28),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3195,(R (R Z7684 u64 64) u88 88),Z3195,Z3195⟩,(R (R Z4571 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5111 u14 14) u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1464 u76 76),(R Z5669 u100 100),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u49 Z2532 49),(R Z6484 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5222,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R (R (R Z5803 u56 56) u102 102) u120 120),Z1606,Z1606⟩,⟨(R (R Z2786 u102 102) u120 120),Z6668,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,Z3879⟩,⟨⟨Z993,Z5328,Z993,Z993⟩,⟨(R u109 Z2121 109),(R (R Z6026 u64 64) u68 68),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R Z7308 u88 88),Z3044,Z3044⟩,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u29 Z1255 29),Z5509,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2321 109),(R Z6250 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,(R Z7753 u64 64),Z3259,Z3259⟩,(R (R Z4655 u106 106) u112 112)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),(R Z5135 u14 14),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1489 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2586 49),(R Z6520 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3708⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z5246,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2927 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4156 u14 14) u102 102)⟩,⟨⟨(R Z1039 u68 68),(R Z5379 u100 100),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2209,(R Z6068 u70 70),Z2209,Z2209⟩,⟨Z3079,Z7494,Z3079,Z3079⟩,Z4426⟩,⟨⟨Z1341,Z5540,Z1341,Z1341⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,Z3319,(R Z4702 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5070 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1385 u28 28),(R (R Z5594 u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2497 49),Z6412,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3460⟩,⟨⟨(R u12 Z517 12),(R (R Z5163 u14 14) u102 102),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1529 93),(R Z5738 u112 112),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2651 u56 56),Z6576,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3774⟩,⟨⟨Z931,(R Z5282 u102 102),Z931,Z931⟩,⟨(R u103 Z1809 103),(R (R Z5960 u68 68) u71 71),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2994,(R Z6850 u68 68),Z2994,Z2994⟩,Z4210⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z5434 u102 102),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2247,(R Z6148 u71 71),Z2247,Z2247⟩,⟨Z3102,(R (R Z7633 u28 28) u88 88),Z3102,Z3102⟩,(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R (R Z5097 u14 14) u112 112),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1412,(R (R (R Z5643 u56 56) u112 112) u120 120),Z1412,Z1412⟩,⟨(R u113 Z2518 113),(R Z6454 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3536⟩,⟨⟨(R Z561 u76 76),(R (R (R Z5189 u14 14) u56 56) u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z5772 u100 100) u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2720 113),Z6644,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3854⟩,⟨⟨Z979,(R (R Z5308 u56 56) u120 120),Z979,Z979⟩,⟨Z1931,(R Z6002 u68 68),Z1931,Z1931⟩,⟨Z3028,(R (R (R Z7117 u64 64) u71 71) u88 88),Z3028,Z3028⟩,Z4252⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R Z5478 u102 102),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u45 Z2298 45),Z6200,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3207,(R (R Z7704 u28 28) u64 64),Z3207,Z3207⟩,(R Z4584 u100 100)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z5118 u14 14) u102 102),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u29 Z1471 29),(R Z5677 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2552 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩,⟨⟨(R u80 Z710 80),(R (R Z5231 u56 56) u120 120),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R (R Z5807 u56 56) u102 102) u112 112) u120 120),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6676,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3885⟩,⟨⟨Z1001,(R (R Z5336 u56 56) u120 120),Z1001,Z1001⟩,⟨Z2151,(R Z6036 u70 70),Z2151,Z2151⟩,⟨Z3048,(R (R Z7332 u28 28) u88 88),Z3048,Z3048⟩,Z4368⟩,⟨⟨(R u93 Z1287 93),Z5519,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2325 109),Z6266,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3291,(R Z7781 u64 64),Z3291,Z3291⟩,(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R (R Z5139 u14 14) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),(R (R (R Z5713 u56 56) u100 100) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2590 49),(R (R Z6532 u28 28) u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5253 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,(R Z5854 u112 112),Z1733,Z1733⟩,⟨Z2942,(R (R (R Z6818 u28 28) u68 68) u88 88),Z2942,Z2942⟩,(R Z4168 u14 14)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5398 u106 106) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2223,(R Z6082 u70 70),Z2223,Z2223⟩,⟨Z3084,(R (R Z7511 u64 64) u88 88),Z3084,Z3084⟩,Z4462⟩,⟨⟨Z1348,(R Z5557 u102 102),Z1348,Z1348⟩,⟨(R u45 Z2394 45),Z6374,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3331,(R (R Z4716 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23188 ok23188)
