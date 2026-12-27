import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s23720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83572547584016) (lf 57349) (lf 57349)) (node (lf 990878240020267148) (lf 810734802801426462) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 614467) (lf 792718756098211854) (lf 614467) (lf 614467)) (lf 3326217)) (node (node (lf 79791760533807327459983364) (lf 109960827043856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 112158642372648) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249124497688531337228) (lf 107762542346308) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3522881)) (node (node (lf 96217938911371) (lf 7527091320773662916632) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 95665967857710) (lf 1450033) (lf 1450033)) (node (lf 1810635) (lf 107762072190996) (lf 1810635) (lf 1810635)) (lf 774708755769425936)) (node (node (lf 6641530511650192507012) (lf 7822230220953321111580) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558569) (lf 963882476215304256) (lf 35737953558569) (lf 35737953558569)) (node (lf 7449960491) (lf 792724797640802342) (lf 7449960491) (lf 7449960491)) (lf 954857684640227372))) (node (node (node (lf 7158066364012550996100) (lf 7526983229984559317008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 7896125284738862252062) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 936833944711200790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3375389)) (node (node (lf 5033287691) (lf 7379400274593406222360) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 6493893499862860808200) (lf 5436448785) (lf 5436448785)) (lf 3359067)) (node (node (lf 44531361882121) (lf 117657945423896) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702993) (lf 100067638165556) (lf 3288702993) (lf 3288702993)) (node (lf 23623114832) (lf 792716004769005590) (lf 23623114832) (lf 23623114832)) (lf 783709901133471768)) (node (node (lf 84023517546404981246148614) (lf 85770363207708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 117661435084876) (lf 417835) (lf 417835)) (node (lf 131407344877742) (lf 114356189265976) (lf 131407344877742) (lf 131407344877742)) (lf 954870335466537012))) (node (node (node (lf 10000375941) (lf 6715389541134645952528) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 918828887084204072) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 1269864) (lf 57729796874311) (lf 57729796874311)) (lf 3326245)) (node (node (lf 86321394720907) (lf 774702701744554008) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304007577765) (lf 94564442964012) (lf 130304007577765) (lf 130304007577765)) (node (lf 64327135158341) (lf 738665112659066888) (lf 64327135158341) (lf 64327135158341)) (lf 3178857)) (node (node (lf 936828446616682632) (lf 86871887822876) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 954862083492184116) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1925351) (lf 114361021104176) (lf 1925351) (lf 1925351)) (lf 13087506460)) (node (node (lf 7895918115861830975622) (lf 85770363469852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 117656200675414) (lf 4362575901) (lf 4362575901)) (lf 7986913395) (lf 116561319460928))) (node (node (node (lf 4765048839) (lf 7527082309176361648144) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981061849222) (lf 963869282075574312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936859236700815496) (lf 91269867831334) (lf 936859236700815496) (lf 936859236700815496)) (lf 3522869)) (node (node (lf 7527046280383705464964) (lf 774702705234247704) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 94566456492076) (lf 34637770711055) (lf 34637770711055)) (node (lf 14967038151) (lf 82472767504396) (lf 14967038151) (lf 14967038151)) (lf 3449251)) (node (node (lf 46731190509573) (lf 6715389547731715719196) (lf 46731190509573) (lf 46731190509573)) (node (lf 103366241058964) (lf 918834385984782390) (lf 103366241058964) (lf 103366241058964)) (node (lf 15906676933) (lf 13288407110) (lf 15906676933) (lf 15906676933)) (lf 112161125400616)) (node (node (lf 10268893321) (lf 94568603549726) (lf 10268893321) (lf 10268893321)) (node (lf 4228309023) (lf 738675560435449868) (lf 4228309023) (lf 4228309023)) (lf 3162371) (lf 786499)))) (node (node (node (node (lf 77978150488493595035746308) (lf 702640709391581200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288046537603203086) (lf 819742000042917918) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1663171) (lf 85221681463310) (lf 1663171) (lf 1663171)) (lf 3162383)) (node (node (lf 79791760605869320014209028) (lf 117657408552976) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128457) (lf 116556688949288) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301381) (lf 108862053990470) (lf 121510062301381) (lf 121510062301381)) (lf 3342661)) (node (node (lf 783705509597364358) (lf 819738701508034584) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3288719405) (lf 918829989951537198) (lf 3288719405) (lf 3288719405)) (node (lf 1826971) (lf 9933078548) (lf 1826971) (lf 1826971)) (lf 878300893047848976)) (node (node (lf 7822230220957683957892) (lf 819740898383806492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 14362001472) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315497005) (lf 1062940778772758566) (lf 7315497005) (lf 7315497005)) (lf 878301994572759086))) (node (node (node (lf 2483101701) (lf 774698303698042896) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 117658348077086) (lf 1466531) (lf 1466531)) (node (lf 12027736542807803314182) (lf 11141341222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3490077)) (node (node (lf 7453250302387237781643) (lf 702645111196188696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 810742497369554988) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724066449) (lf 90169080578056) (lf 114912724066449) (lf 114912724066449)) (lf 3318163)) (node (node (lf 10035389090457605734408) (lf 954846690329395224) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 918833285130879028) (lf 4362477585) (lf 4362477585)) (node (lf 23623114832) (lf 96768029491236) (lf 23623114832) (lf 23623114832)) (lf 10201096216)) (node (node (lf 87421443301511) (lf 7896125283639350624284) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 954875277631717452) (lf 1548459) (lf 1548459)) (lf 7449976913) (lf 107214598045750))) (node (node (node (lf 13221666949) (lf 94567664025616) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 94564442800168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 1269878) (lf 57729259970569) (lf 57729259970569)) (lf 3326247)) (node (node (lf 112710479093899) (lf 10200875032) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 7822338316140471222316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1531287650685304852) (lf 792708304966385672) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3285391)) (node (node (lf 1543675923) (lf 774704900767809564) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 98964503003188) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990891) (lf 11812126768) (lf 1990891) (lf 1990891)) (lf 810734798842003486)) (node (node (lf 7896026205551422750854) (lf 86865713889310) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058221) (lf 738675560167014408) (lf 12685058221) (lf 12685058221)) (lf 13724904574675183108148) (lf 13087260736))) (node (node (node (lf 13355786375) (lf 7527091316375616405520) (lf 13355786375) (lf 13355786375)) (node (lf 22542605918217) (lf 12214255656) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 891809493645049904) (lf 13758980235) (lf 13758980235)) (lf 3211577)) (node (node (lf 1171471) (lf 95667712540696) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 819750793988456494) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430150809) (lf 9396207628) (lf 14430150809) (lf 14430150809)) (lf 3359103)) (node (node (lf 99516339626131) (lf 774704904257503260) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508503) (lf 12214599734) (lf 65424767508503) (lf 65424767508503)) (node (lf 7449944167) (lf 130855843250256) (lf 7449944167) (lf 7449944167)) (lf 116561319460904)) (node (node (lf 237595) (lf 774706005782396958) (lf 237595) (lf 237595)) (node (lf 8523341855) (lf 882790748511567884) (lf 8523341855) (lf 8523341855)) (lf 3260675) (lf 963886874261880899)))) (node (node (node (node (lf 1597573) (lf 702640711002193936) (lf 1597573) (lf 1597573)) (node (lf 855771350710796430) (lf 10603724830) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 46734412128261) (lf 891797948303196180) (lf 46734412128261) (lf 46734412128261)) (lf 3408145)) (node (node (lf 110511187435657) (lf 79173293703184) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020251147) (lf 783720897457799212) (lf 3020251147) (lf 3020251147)) (node (lf 130306960629957) (lf 130852286480488) (lf 130306960629957) (lf 130306960629957)) (lf 3342663)) (node (node (lf 1187857) (lf 963853888912883736) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 11677974574) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832804045) (lf 10066788374) (lf 14832804045) (lf 14832804045)) (lf 918841536031588368)) (node (node (lf 30238247673875) (lf 7896026204447548293148) (lf 30238247673875) (lf 30238247673875)) (node (lf 516157) (lf 116556688949312) (lf 516157) (lf 516157)) (node (lf 15906676909) (lf 96764003024944) (lf 15906676909) (lf 15906676909)) (lf 963865983540641827))) (node (node (node (lf 4630618117) (lf 79169132494864) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 954849990877544478) (lf 29140078338053) (lf 29140078338053)) (node (lf 963880284776317062) (lf 1269816) (lf 963880284776317062) (lf 963880284776317062)) (lf 3473695)) (node (node (lf 24740957921293) (lf 6715326495137909162008) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421184014633310388236) (lf 100067101294636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027391120) (lf 107761266884616) (lf 14027391120) (lf 14027391120)) (lf 3473761)) (node (node (lf 97316511015049) (lf 83571340214296) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879678096) (lf 98964502741044) (lf 11879678096) (lf 11879678096)) (node (lf 843843) (lf 11006820388) (lf 843843) (lf 843843)) (lf 107212585287704)) (node (node (lf 118209782161559) (lf 117658213859356) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564827) (lf 112158642536524) (lf 1564827) (lf 1564827)) (lf 7449747505) (lf 954870335600754742))) (node (node (node (lf 1543577607) (lf 6715398548333900709904) (lf 1543577607) (lf 1543577607)) (node (lf 30239724216359) (lf 900815587817930792) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 882795697320525860) (lf 110514274869385) (lf 110514274869385)) (lf 3391789)) (node (node (lf 95118293082253) (lf 6420241640352802766872) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 116559775957036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990909030104334484) (lf 792708308187611144) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178869)) (node (node (lf 7748434236364146507923) (lf 918820090991149084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 954863182198341686) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7047258181) (lf 15838576696) (lf 7047258181) (lf 7047258181)) (lf 94568939094056)) (node (node (lf 31337759301641) (lf 963857187447570462) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548461) (lf 936833943771676680) (lf 1548461) (lf 1548461)) (lf 69826975162455) (lf 13690830915))) (node (node (node (lf 11208417415) (lf 819734305474789392) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128487) (lf 117653516058664) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 96767426084912) (lf 44535388921869) (lf 44535388921869)) (lf 3506491)) (node (node (lf 81604190059559036492267526) (lf 810731500105793560) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 819750796135940142) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295834777) (lf 7674638245168773726220) (lf 14295834777) (lf 14295834777)) (lf 3473791)) (node (node (lf 99516339658901) (lf 7527055294175667142684) (lf 99516339658901) (lf 99516339658901)) (node (lf 855784546461073558) (lf 954863185017077814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7449927751) (lf 966760) (lf 7449927751) (lf 7449927751)) (lf 878297596391964716)) (node (node (lf 1269907) (lf 783713203023888414) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568176) (lf 1071941932861472780) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 3350935) (lf 116561319805012)))) (node (node (node (node (lf 1597575) (lf 6346391609265000529936) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 86869874835486) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 738675561106538518) (lf 112713432342661) (lf 112713432342661)) (lf 3277079)) (node (node (lf 900803497552822404) (lf 6420169582758764707864) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15772000427) (lf 783720901618548780) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 76974940848136) (lf 53331750395977) (lf 53331750395977)) (lf 3424597)) (node (node (lf 26939175854089) (lf 112160387203096) (lf 26939175854089) (lf 26939175854089)) (node (lf 26941055115281) (lf 963865986225324078) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832738461) (lf 10067181590) (lf 14832738461) (lf 14832738461)) (lf 79173293465616)) (node (node (lf 47832447000599) (lf 10469507100) (lf 47832447000599) (lf 47832447000599)) (node (lf 1007677) (lf 112163608428616) (lf 1007677) (lf 1007677)) (node (lf 8523735147) (lf 882802290967740464) (lf 8523735147) (lf 8523735147)) (lf 819754092724666420))) (node (node (node (lf 9463472261) (lf 79171279978512) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 783720896249823272) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 13288128539) (lf 1646665) (lf 1646665)) (lf 3195173)) (node (node (lf 42333143932933) (lf 7822131139562495524888) (lf 42333143932933) (lf 42333143932933)) (node (lf 95119232770189) (lf 819749698637578284) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309199059) (lf 9127755784) (lf 16309199059) (lf 16309199059)) (lf 3195235)) (node (node (lf 114908697043081) (lf 6641539521041959993372) (lf 114908697043081) (lf 114908697043081)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 1925349) (lf 11140923430) (lf 1925349) (lf 1925349)) (lf 783715955829489692)) (node (node (lf 100615985488007) (lf 954848889352650780) (lf 100615985488007) (lf 100615985488007)) (node (lf 855787295240175770) (lf 14362329174) (lf 855787295240175770) (lf 855787295240175770)) (lf 1657385143260479536) (lf 112163272884288))) (node (node (node (lf 2617368583) (lf 7895990169053459496976) (lf 2617368583) (lf 2617368583)) (node (lf 127005875364007) (lf 95665967710248) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 792724804284579878) (lf 14027399365) (lf 14027399365)) (lf 3359023)) (node (node (lf 112710479093893) (lf 7527046284777389129752) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189316623) (lf 7896161321232462676012) (lf 26941189316623) (lf 26941189316623)) (node (lf 1540295949585891398) (lf 936823496263729160) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3342709)) (node (node (lf 29139004497941) (lf 85768349745180) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366241173668) (lf 109963377180726) (lf 103366241173668) (lf 103366241173668)) (node (lf 7852564549) (lf 13154189380) (lf 7852564549) (lf 7852564549)) (lf 100059182333987)) (node (node (lf 1261038683667218440) (lf 6641602572536254922782) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362592303) (lf 698139315498287116) (lf 4362592303) (lf 4362592303)) (lf 15839494332) (lf 14228676692))) (node (node (node (lf 13745036271623) (lf 954842291477413904) (lf 13745036271623) (lf 13745036271623)) (node (lf 31339370061861) (lf 13422362664) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 891820488761327684) (lf 44535388872717) (lf 44535388872717)) (lf 3408193)) (node (node (lf 96216999387275) (lf 7896017195049270280216) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781442908838841073806) (lf 11677466670) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 680011) (lf 9530425358) (lf 680011) (lf 680011)) (lf 878287698908119056)) (node (node (lf 99516339626117) (lf 783712103512260636) (lf 99516339626117) (lf 99516339626117)) (node (lf 104465886920854) (lf 963880277192015936) (lf 104465886920854) (lf 104465886920854)) (node (lf 16040911047) (lf 747687701855387684) (lf 16040911047) (lf 16040911047)) (lf 878301994438541356)) (node (node (lf 1279038238836817932) (lf 7527082316872943042590) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 698140415144149006) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 3547567) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 548869) (lf 7822104113566684741648) (lf 548869) (lf 548869)) (node (lf 990895282651873428) (lf 819741997895434270) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 882790748645785614) (lf 680003) (lf 680003)) (lf 3178765)) (node (node (lf 79791760605864921497911300) (lf 112159850332176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 786472) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 936857584546742342) (lf 114912724082885) (lf 114912724082885)) (lf 3547567)) (node (node (lf 96217938911367) (lf 100065759117336) (lf 96217938911367) (lf 96217938911367)) (node (lf 26941189365801) (lf 109962840309806) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810587) (lf 108861583835156) (lf 1810587) (lf 1810587)) (lf 774698305241579536)) (node (node (lf 7822122132367603810436) (lf 7896017197248293535772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558553) (lf 112156629106752) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040960235) (lf 792724800862027814) (lf 16040960235) (lf 16040960235)) (lf 954870334929666092))) (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 918821191845249054) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 85222218334230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3391773)) (node (node (lf 9597722763) (lf 7526974227183351070744) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223433) (lf 7674485120582419595272) (lf 6510223433) (lf 6510223433)) (lf 3391835)) (node (node (lf 44533509398541) (lf 10201333784) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 7822239241346715402292) (lf 35737416572945) (lf 35737416572945)) (node (lf 23623114832) (lf 792716005574311958) (lf 23623114832) (lf 23623114832)) (lf 819738698689306648)) (node (node (lf 84023517546408279781031942) (lf 7822320292945868685340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558540946620442) (lf 13690994764) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16040935598) (lf 7674737355146901635140) (lf 16040935598) (lf 16040935598)) (lf 963877534721294388))) (node (node (node (lf 11074117765) (lf 774698305040252944) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 11543085096) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 15838961772) (lf 44535120453641) (lf 44535120453641)) (lf 3162407)) (node (node (lf 95117487743115) (lf 819738698689347608) (lf 95117487743115) (lf 95117487743115)) (node (lf 130304007577741) (lf 94566456229932) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (lf 3211625)) (node (node (lf 7674638247921714299016) (lf 7895918118056491204636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 954862085505450036) (lf 1482805) (lf 1482805)) (node (lf 1990887) (lf 11812012080) (lf 1990887) (lf 1990887)) (lf 107212853723164)) (node (node (lf 7896026205551489900690) (lf 774706000279437342) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 107762542403652) (lf 4094074925) (lf 4094074925)) (lf 16309174450) (lf 117653516058659))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 98962489376808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 1071947981182058534) (lf 1663051) (lf 1663051)) (lf 3359031)) (node (node (lf 7527046286980976582794) (lf 774702707247513624) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026049777679) (lf 98967723868206) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 96766418878476) (lf 14430036119) (lf 14430036119)) (lf 3187075)) (node (node (lf 46732801187861) (lf 7527046286976412385308) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 918834387998048310) (lf 1499191) (lf 1499191)) (node (lf 15906676901) (lf 13288505414) (lf 15906676901) (lf 15906676901)) (lf 112163272884264)) (node (node (lf 10268876937) (lf 7822194193255813709854) (lf 10268876937) (lf 10268876937)) (node (lf 8523341879) (lf 747682759690207244) (lf 8523341879) (lf 8523341879)) (lf 3195139) (lf 1597536)))) (node (node (node (node (lf 1106053) (lf 6346382602065745772560) (lf 1106053) (lf 1106053)) (node (lf 1288063580369010710) (lf 819742002056183838) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1728707) (lf 1071941932995690510) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 84122371432583) (lf 9664462864) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 117654187327528) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306155323589) (lf 114359612014672) (lf 130306155323589) (lf 130306155323589)) (lf 3162439)) (node (node (lf 783713206245908618) (lf 819738703521300504) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737416622121) (lf 116559910174766) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728667) (lf 792714902036152340) (lf 1728667) (lf 1728667)) (lf 878301992559493136)) (node (node (lf 7822230220957885309060) (lf 7527091322972686172188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638497305) (lf 786496) (lf 31339638497305) (lf 31339638497305)) (node (lf 15906726093) (lf 882802288551723056) (lf 15906726093) (lf 15906726093)) (lf 107214061174830))) (node (node (node (lf 4630585349) (lf 783705503087001616) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 10603986974) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 11811553307) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3359007)) (node (node (lf 1155085) (lf 702645113209454616) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 810742499382820908) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027423944) (lf 91268592222216) (lf 14027423944) (lf 14027423944)) (lf 3375457)) (node (node (lf 79724190736521) (lf 954846692342661144) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526737) (lf 12080119860) (lf 97318524526737) (lf 97318524526737)) (node (lf 843877) (lf 11006312484) (lf 843877) (lf 843877)) (lf 13087473688)) (node (node (lf 100615985504407) (lf 918820092333621276) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 954875279644983372) (lf 1548443) (lf 1548443)) (lf 7449976881) (lf 12214362166))) (node (node (node (lf 13221798021) (lf 774698307187736592) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 94566456066088) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874249) (lf 747687708499165220) (lf 57729796874249) (lf 57729796874249)) (lf 3195179)) (node (node (lf 86321394720901) (lf 963853888912687128) (lf 86321394720901) (lf 86321394720901)) (node (lf 8707709976289488486564) (lf 7896125292435443646508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916741) (lf 7231916385199915925512) (lf 14295916741) (lf 14295916741)) (lf 3375473)) (node (node (lf 10134659219) (lf 783712100156768284) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864357) (lf 900819985864589366) (lf 64325255864357) (lf 64325255864357)) (node (lf 1925315) (lf 13153894456) (lf 1925315) (lf 1925315)) (lf 10603749406)) (node (node (lf 1253401) (lf 918821190502776862) (lf 1253401) (lf 1253401)) (node (lf 12685058205) (lf 85221278416904) (lf 12685058205) (lf 12685058205)) (lf 1675403389523623988) (lf 13423108168))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241189) (lf 100062001020968) (lf 57727112241189) (lf 57727112241189)) (node (lf 1679437) (lf 936845489918836784) (lf 1679437) (lf 1679437)) (lf 3277113)) (node (node (lf 17043571204107) (lf 7895990173451506008088) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318524477583) (lf 100067235512366) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761481) (lf 7674584201973245181964) (lf 1761481) (lf 1761481)) (lf 3383707)) (node (node (lf 117108525670547) (lf 774704906270769180) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 12214845494) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986815079) (lf 13959594064) (lf 7986815079) (lf 7986815079)) (lf 117660831105064)) (node (node (lf 253979) (lf 783713200876404766) (lf 253979) (lf 253979)) (node (lf 12819292335) (lf 891797947766325260) (lf 12819292335) (lf 12819292335)) (lf 3293443) (lf 963886881576763476)))) (node (node (node (node (lf 1138823) (lf 7526974222785304559632) (lf 1138823) (lf 1138823)) (node (lf 999886538786652302) (lf 954849988058808350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 55530505150469) (lf 936833944576983060) (lf 55530505150469) (lf 55530505150469)) (lf 3457297)) (node (node (lf 684626317392527492) (lf 5829873772398985314328) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 95669054717996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 10402840680) (lf 130305886822541) (lf 130305886822541)) (lf 3391821)) (node (node (lf 9346855575561) (lf 83569326686232) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477615) (lf 7896161322331974303790) (lf 4362477615) (lf 4362477615)) (node (lf 1810645) (lf 107762206408726) (lf 1810645) (lf 1810645)) (lf 9664225296)) (node (node (lf 30238650343447) (lf 819740900531290140) (lf 30238650343447) (lf 30238650343447)) (node (lf 499763) (lf 117654187327552) (lf 499763) (lf 499763)) (node (lf 15906480301) (lf 96764808331312) (lf 15906480301) (lf 15906480301)) (lf 95663954444323))) (node (node (node (lf 2483200005) (lf 900799095143464976) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 963857188119035934) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 13153894427) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3490079)) (node (node (lf 42333143965709) (lf 711652308303462424) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651596) (lf 7822239236948668891180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912656949392) (lf 108860778528776) (lf 114912656949392) (lf 114912656949392)) (lf 3490145)) (node (node (lf 114908697059465) (lf 711654505716105244) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 7822320306140008218676) (lf 1466419) (lf 1466419)) (node (lf 942147) (lf 96768163708966) (lf 942147) (lf 942147)) (lf 89620666974236)) (node (node (lf 100615985488019) (lf 10469769244) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 14227865684) (lf 1466539) (lf 1466539)) (lf 7315726417) (lf 100062001020963))) (node (node (node (lf 2617319431) (lf 783705504295010320) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 11677319208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 891802896575283236) (lf 14027399367) (lf 14027399367)) (lf 3440941)) (node (node (lf 112710479126669) (lf 6641602569237720039448) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 74773770469384) (lf 1761367) (lf 1761367)) (lf 3195253)) (node (node (lf 1220629) (lf 10469310492) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 963870381587300406) (lf 99517816152213) (lf 99517816152213)) (node (lf 7047258149) (lf 966712) (lf 7047258149) (lf 7047258149)) (lf 107213926793256)) (node (node (lf 31337759285257) (lf 86867861372958) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548445) (lf 85221278810120) (lf 1548445) (lf 1548445)) (lf 69826975031351) (lf 13691805772))) (node (node (node (lf 13355901063) (lf 900799095143661584) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174537) (lf 6442975272) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 108862053597240) (lf 42336231399437) (lf 42336231399437)) (lf 3522875)) (node (node (lf 9961448974183116652550) (lf 7379508360984463310872) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 819750798149206062) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745049) (lf 936825693676175372) (lf 1745049) (lf 1745049)) (lf 3506559)) (node (node (lf 117108525703317) (lf 95667980976156) (lf 117108525703317) (lf 117108525703317)) (node (lf 104465887019174) (lf 963870384271835190) (lf 104465887019174) (lf 104465887019174)) (node (lf 7449927719) (lf 15838658668) (lf 7449927719) (lf 7449927719)) (lf 810742494416699427)) (node (node (lf 1269899) (lf 783713205037154334) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 85221547343884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 3449251) (lf 5756068777307456864272)))) (node (node (node (node (lf 1204363) (lf 6420178585559972954128) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 109961766567966) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 792718756635082774) (lf 117111747289221) (lf 117111747289221)) (lf 3326231)) (node (node (lf 900803498022609030) (lf 6641530511643681980440) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452171) (lf 6715425585324827770924) (lf 11745452171) (lf 11745452171)) (node (lf 44535388905489) (lf 6493884492663606050824) (lf 44535388905489) (lf 44535388905489)) (lf 3359063)) (node (node (lf 44531361898505) (lf 7896125281440327368728) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288703017) (lf 95665968119854) (lf 3288703017) (lf 3288703017)) (node (lf 1810589) (lf 10067279894) (lf 1810589) (lf 1810589)) (lf 107212048416784)) (node (node (lf 30238650327059) (lf 954848888547180572) (lf 30238650327059) (lf 30238650327059)) (node (lf 516139) (lf 13422559304) (lf 516139) (lf 516139)) (node (lf 8523735143) (lf 891809490222497840) (lf 8523735143) (lf 8523735143)) (lf 878301994975412276))) (node (node (node (lf 10000343173) (lf 79173293244432) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 810742494416699432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 13288824902) (lf 44535120453701) (lf 44535120453701)) (lf 3227941)) (node (node (lf 42334217674757) (lf 7895918115857467949080) (lf 42334217674757) (lf 42334217674757)) (node (lf 130303739125925) (lf 11543248940) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 9127772168) (lf 14295916691) (lf 14295916691)) (lf 3309923)) (node (node (lf 114910844559501) (lf 6715326497336932417564) (lf 114910844559501) (lf 114910844559501)) (node (lf 16308936883) (lf 117659824472116) (lf 16308936883) (lf 16308936883)) (node (lf 1990885) (lf 11141038118) (lf 1990885) (lf 1990885)) (lf 819740897712562204)) (node (node (lf 118208171532423) (lf 954848891365916700) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 1032288) (lf 1548349) (lf 1548349)) (lf 1657385143260282928) (lf 524323))) (node (node (node (lf 4764852231) (lf 783705508455759888) (lf 4764852231) (lf 4764852231)) (node (lf 819750800901554310) (lf 98960341893160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 882796796832153638) (lf 114912455598217) (lf 114912455598217)) (lf 3457327)) (node (node (lf 112711552966797) (lf 94568200896536) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060967) (lf 954857687458938924) (lf 61026184060967) (lf 61026184060967)) (node (lf 1540278906820018198) (lf 78074720927756) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3162487)) (node (node (lf 46731190542357) (lf 85770363011100) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366241173652) (lf 900819987475267638) (lf 103366241173652) (lf 103366241173652)) (node (lf 7852564517) (lf 13154287684) (lf 7852564517) (lf 7852564517)) (lf 107214597963816)) (node (node (lf 1261038683667202056) (lf 6715389548831227346974) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362592287) (lf 698140415009931276) (lf 4362592287) (lf 4362592287)) (lf 1720444884832141374) (lf 14362001475))) (node (node (node (lf 22541666230281) (lf 79171280175120) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 963880277192015912) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 936856485035114564) (lf 59928551661581) (lf 59928551661581)) (lf 3440961)) (node (node (lf 87420906365063) (lf 810731502253277208) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 954858784151830574) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1558312546783019034) (lf 7674638246268285353998) (lf 1558312546783019034) (lf 1558312546783019034)) (lf 878288798419763216)) (node (node (lf 117108525670533) (lf 783712105525526556) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 109959619084352) (lf 35737953558581) (lf 35737953558581)) (node (lf 16040911015) (lf 747687705076613156) (lf 16040911015) (lf 16040911015)) (lf 107213926957100)) (node (node (lf 1279055281468424212) (lf 98966650126366) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1441187618913452080) (lf 10403037198) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 3178761) (lf 6715299469142098378768))))) (node (node (node (node (node (lf 548871) (lf 684626316653428752) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 7822239229252087496734) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1614019) (lf 891797947900542990) (lf 1614019) (lf 1614019)) (lf 3195149)) (node (node (lf 79791760605869319544422404) (lf 918813497277120528) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 1032232) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724082829) (lf 108862053875782) (lf 114912724082829) (lf 114912724082829)) (lf 3195205)) (node (node (lf 6420178585566483398790) (lf 7822239225953552613400) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 112161863598126) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827027) (lf 114359142055956) (lf 1827027) (lf 1827027)) (lf 878296495001272336)) (node (node (lf 7822230220957885309074) (lf 810733701276532764) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772715033) (lf 112158642372672) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906726059) (lf 882796790993584166) (lf 15906726059) (lf 15906726059)) (lf 963877534184423468))) (node (node (node (lf 872488965) (lf 711647912404434960) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 918821193858514974) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 11007123492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3440925)) (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 7822230229749414133804) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416017) (lf 81372987424776) (lf 5436416017) (lf 5436416017)) (lf 3440987)) (node (node (lf 44533509398537) (lf 10201579544) (lf 44533509398537) (lf 44533509398537)) (node (lf 4362477609) (lf 819754094670823476) (lf 4362477609) (lf 4362477609)) (node (lf 2883681) (lf 792716005708529686) (lf 2883681) (lf 2883681)) (lf 107212584779800)) (node (node (lf 87421443301523) (lf 900805695837372444) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 13691240524) (lf 1564861) (lf 1564861)) (node (lf 16040902830) (lf 936856481612562500) (lf 16040902830) (lf 16040902830)) (lf 107214464335924))) (node (node (node (lf 13221601413) (lf 7379472327789397770256) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 954857684640038952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729259986953) (lf 15838699628) (lf 57729259986953) (lf 57729259986953)) (lf 3211559)) (node (node (lf 112709673787531) (lf 83567179005976) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812884133) (lf 109962706092076) (lf 130304812884133) (lf 130304812884133)) (node (lf 1531287650685304900) (lf 747672308692598792) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3309929)) (node (node (lf 936845489248256140) (lf 711654509474201628) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339638579221) (lf 963869282746941492) (lf 31339638579221) (lf 31339638579221)) (node (lf 1892547) (lf 129754184122416) (lf 1892547) (lf 1892547)) (lf 107212987236382)) (node (node (lf 7896026202252887867526) (lf 783713199668396062) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 698134917183275016) (lf 4094074909) (lf 4094074909)) (lf 1675403390463279156) (lf 117660831105088))) (node (node (node (lf 10134560903) (lf 810727106220032016) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 98964502642728) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181279307) (lf 96767425577008) (lf 7181279307) (lf 7181279307)) (lf 3424567)) (node (node (lf 7527046286980775231620) (lf 783709902341521432) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91276186993368266130636814) (lf 810743596881182766) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150857) (lf 9395699724) (lf 14430150857) (lf 14430150857)) (lf 3219847)) (node (node (lf 86321931657363) (lf 94568469331996) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 116560447045686) (lf 31339772698647) (lf 31339772698647)) (node (lf 15369543845) (lf 13288521798) (lf 15369543845) (lf 15369543845)) (lf 1335336)) (node (node (lf 84122707067016) (lf 7895981169550786134046) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228243487) (lf 792718755963994124) (lf 4228243487) (lf 4228243487)) (lf 3219847) (lf 1032259)))) (node (node (node (node (lf 1138821) (lf 6420169578360718196752) (lf 1138821) (lf 1138821)) (node (lf 1288063580369010702) (lf 900806791725056030) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 46734412161093) (lf 738675560972320788) (lf 46734412161093) (lf 46734412161093)) (lf 3244303)) (node (node (lf 84122371432581) (lf 9664708624) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 8456503336) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1071971070926241872) (lf 114912724033677) (lf 114912724033677)) (lf 3211591)) (node (node (lf 783713206245908614) (lf 918817891968090136) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189333009) (lf 117659421818926) (lf 26941189333009) (lf 26941189333009)) (node (lf 1663131) (lf 90170020102166) (lf 1663131) (lf 1663131)) (lf 107212047908880)) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 1032256) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906726061) (lf 891809487940681776) (lf 15906726061) (lf 15906726061)) (lf 918829992434565166))) (node (node (node (lf 1409392645) (lf 810727101253877776) (lf 1409392645) (lf 1409392645)) (node (lf 29140078370853) (lf 10604232734) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044231) (lf 11812429872) (lf 127008023044231) (lf 127008023044231)) (lf 3408159)) (node (node (lf 24740152582155) (lf 6346391613663047041048) (lf 24740152582155) (lf 24740152582155)) (node (lf 90671650296583557193433100) (lf 819749694476828716) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912656949392) (lf 96766150443016) (lf 114912656949392) (lf 114912656949392)) (lf 3408225)) (node (node (lf 97316511015053) (lf 963853889584152600) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318457409680) (lf 963869282075672628) (lf 97318457409680) (lf 97318457409680)) (node (lf 942181) (lf 114360215797796) (lf 942181) (lf 942181)) (lf 954870333587488792)) (node (node (lf 118208171548823) (lf 918820094346887196) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564851) (lf 963882476886474828) (lf 1564851) (lf 1564851)) (lf 7449944145) (lf 13087719478))) (node (node (node (lf 1105927) (lf 774698309201002512) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 819750793317302312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 792723704772952100) (lf 114912455614661) (lf 114912455614661)) (lf 3309867)) (node (node (lf 95117487743109) (lf 83569326489624) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 918828888426643500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14832804037) (lf 7305703361494888349704) (lf 14832804037) (lf 14832804037)) (lf 3457393)) (node (node (lf 12013707411) (lf 819740897712603164) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 918834384642506806) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929278100447367282850) (lf 13959299128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 13087522846)) (node (node (lf 13745439023113) (lf 10603528222) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548469) (lf 882790748243132424) (lf 1548469) (lf 1548469)) (lf 69826975260759) (lf 13423370312))) (node (node (node (lf 11208351879) (lf 7822239221555506102288) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061863) (lf 100064014286888) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535388921925) (lf 96767425970224) (lf 44535388921925) (lf 44535388921925)) (lf 3359035)) (node (node (lf 17043571204103) (lf 783709904489005080) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403519221927) (lf 7822239238048180518958) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761433) (lf 747674507715854348) (lf 1761433) (lf 1761433)) (lf 3408255)) (node (node (lf 117110136283283) (lf 6715398554930970476572) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 7896161326730020814902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7047274567) (lf 13959610448) (lf 7047274567) (lf 7047274567)) (lf 13087260712)) (node (node (lf 1286299) (lf 7527055295275178770462) (lf 1286299) (lf 1286299)) (node (lf 12819292319) (lf 936833944040112140) (lf 12819292319) (lf 12819292319)) (lf 3318163) (lf 116554675683395)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (node (lf 999903581552459926) (lf 963857187447767070) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 85222084116500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3522833)) (node (node (lf 7379382255801213173892) (lf 702645107438092312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 7895990184446622285868) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 130852286529646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3375445)) (node (node (lf 26939175854093) (lf 83571339952152) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288719377) (lf 954858784957300782) (lf 3288719377) (lf 3288719377)) (node (lf 14832803997) (lf 108861718052886) (lf 14832803997) (lf 14832803997)) (lf 13087408144)) (node (node (lf 47830836387863) (lf 819740902544556060) (lf 47830836387863) (lf 47830836387863)) (node (lf 499755) (lf 117656200593472) (lf 499755) (lf 499755)) (node (lf 1067481769849749676) (lf 96764942549040) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 95665967710243))) (node (node (node (lf 4630683653) (lf 918813493921382416) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275589) (lf 963857190132301854) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486466154191170060422) (lf 13154607172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3522847)) (node (node (lf 42334217707533) (lf 7526983234382605828120) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 7896026213243641315372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5839167571) (lf 114358336749576) (lf 5839167571) (lf 5839167571)) (lf 3514795)) (node (node (lf 114910844559503) (lf 6346391615862070296604) (lf 114910844559503) (lf 114910844559503)) (node (lf 3691421747) (lf 112162266251316) (lf 3691421747) (lf 3691421747)) (node (lf 106994141370981130044981282) (lf 11140530214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 107212853018652)) (node (node (lf 118208171532435) (lf 10470015004) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 14228111444) (lf 1466523) (lf 1466523)) (lf 7315726385) (lf 107214598553654))) (node (node (node (lf 4764803079) (lf 7527055287578597376016) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 954858784151683112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 90170356203556) (lf 114912455614601) (lf 114912455614601)) (lf 3457325)) (node (node (lf 112711552868493) (lf 6715389545532692463640) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 11543511084) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 7674728314962298044424) (lf 65426781003799) (lf 65426781003799)) (lf 3277173)) (node (node (lf 29139004465171) (lf 954848888546983964) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 100062001102902) (lf 103915996881045) (lf 103915996881045)) (node (lf 7315693637) (lf 108864805060676) (lf 7315693637) (lf 7315693637)) (lf 95668450738216)) (node (node (lf 1261021641035644936) (lf 86869874638878) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564735) (lf 1071941932593037320) (lf 1564735) (lf 1564735)) (lf 13798700558169410289718) (lf 954875276826345539))) (node (node (node (lf 13356032135) (lf 918813493921579024) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999399) (lf 8456241192) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 114359611818040) (lf 59928551710733) (lf 59928551710733)) (lf 3350935)) (node (node (lf 9961448981879698046982) (lf 7527082313574408159256) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7010555477762724118670) (lf 900815587818078254) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1646745) (lf 96766553096206) (lf 1646745) (lf 1646745)) (lf 3539327)) (node (node (lf 99516071190661) (lf 7822203199355556839452) (lf 99516071190661) (lf 99516071190661)) (node (lf 104465887019158) (lf 100064014630966) (lf 104465887019158) (lf 104465887019158)) (node (lf 7986798663) (lf 15972876398) (lf 7986798663) (lf 7986798663)) (lf 878300894926897196)) (node (node (lf 1286173) (lf 6715425577628246376478) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702584) (lf 85221547360268) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 3482023) (lf 5829855753602429288464)))) (node (node (node (node (lf 1335443) (lf 6715326490739862650896) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 900806795349000222) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 882790749182656534) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3424537)) (node (node (lf 900803498022609028) (lf 6715317487938654404632) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 15772016811) (lf 810742495222071340) (lf 15772016811) (lf 15772016811)) (node (lf 6510223437) (lf 7674476113383164837896) (lf 6510223437) (lf 6510223437)) (lf 3408215)) (node (node (lf 44533509398543) (lf 918817895323631640) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 819754092523339828) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967038111) (lf 10067296278) (lf 14967038111) (lf 14967038111)) (lf 878287699444989976)) (node (node (lf 47830836371475) (lf 963856087936139292) (lf 47830836371475) (lf 47830836371475)) (node (lf 516123) (lf 13422805064) (lf 516123) (lf 516123)) (node (lf 8523735087) (lf 936845486496284720) (lf 8523735087) (lf 8523735087)) (lf 918833285130903604))) (node (node (node (lf 11074084997) (lf 6420241635954756255760) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 94562295316520) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 13288562758) (lf 57729259987013) (lf 57729259987013)) (lf 3260709)) (node (node (lf 42334217805837) (lf 711652310450946072) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125901) (lf 954857684640202796) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309215443) (lf 6125057697579801018376) (lf 16309215443) (lf 16309215443)) (lf 3342691)) (node (node (lf 114910844559497) (lf 711654507326717980) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 12080382004) (lf 12282388627) (lf 12282388627)) (node (lf 1876163) (lf 11811618864) (lf 1876163) (lf 1876163)) (lf 107212853215260)) (node (node (lf 118209782210711) (lf 963856088607408156) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 963886876946251860) (lf 4362575925) (lf 4362575925)) (lf 1657385142991847472) (lf 548928))) (node (node (node (lf 2617434119) (lf 6715425569931664982032) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652258) (lf 918833285130780712) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13490495625) (lf 891803996086911014) (lf 13490495625) (lf 13490495625)) (lf 3391797)) (node (node (lf 6346382602072256233604) (lf 7822194189957278826520) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060943) (lf 963864884700430380) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134471) (lf 6493893502061884063756) (lf 14430134471) (lf 14430134471)) (lf 3252619)) (node (node (lf 46732801155093) (lf 6420241642551826022428) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517749035156) (lf 112162400469046) (lf 99517749035156) (lf 99517749035156)) (node (lf 6778560549) (lf 13154304068) (lf 6778560549) (lf 6778560549)) (lf 109962102112296)) (node (node (lf 84122774184073) (lf 774706001621647390) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 10403020812) (lf 8523358271) (lf 8523358271)) (lf 1720444884832075838) (lf 14362894422))) (node (node (node (lf 40133852274697) (lf 79173293441040) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 109959619084328) (lf 57727649128485) (lf 57727649128485)) (node (lf 12248998395249496195084) (lf 107762542248004) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3473729)) (node (node (lf 96216999387271) (lf 810731504266543128) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715618958) (lf 963865983540789294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827037) (lf 82473304375316) (lf 1827037) (lf 1827037)) (lf 89619861667856)) (node (node (lf 117110136348821) (lf 7379508363183486566428) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 13690830912) (lf 31339772813353) (lf 31339772813353)) (node (lf 15503777959) (lf 792723698129174564) (lf 15503777959) (lf 15503777959)) (lf 13087637548)) (node (node (lf 1279055281468424204) (lf 7896017198347805163550) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 565315) (lf 738675560569667598) (lf 565315) (lf 565315)) (lf 3211529) (lf 684626312492679184))))) (node (node (node (node (node (lf 548883) (lf 5829873768000938803216) (lf 548883) (lf 548883)) (node (lf 8117414155484147122316) (lf 7896026205547059920926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630403) (lf 936833944174329870) (lf 1630403) (lf 1630403)) (lf 3244301)) (node (node (lf 79791760605869320014209030) (lf 116557896908816) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728186064937) (lf 116554675683368) (lf 57728186064937) (lf 57728186064937)) (node (lf 130305886871749) (lf 1071965573368102982) (lf 130305886871749) (lf 130305886871749)) (lf 3293509)) (node (node (lf 711647915559436422) (lf 7896026202248525037592) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365777) (lf 7896125293534955274286) (lf 26941189365777) (lf 26941189365777)) (node (lf 1827019) (lf 9932963860) (lf 1827019) (lf 1827019)) (lf 878297594512916496)) (node (node (lf 7822230218758660702340) (lf 810733703289798684) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542185) (lf 14227767360) (lf 35737953542185) (lf 35737953542185)) (node (lf 1941613) (lf 91266444886054) (lf 1941613) (lf 1941613)) (lf 94564442800163))) (node (node (node (lf 1409359877) (lf 711647914417700880) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 116558836432926) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 11006861348) (lf 1630279) (lf 1630279)) (lf 3473693)) (node (node (lf 13624254603) (lf 7895909108658213191704) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 7896017206044386557996) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223377) (lf 82472499068936) (lf 6510223377) (lf 6510223377)) (lf 3539291)) (node (node (lf 10035389090457605750796) (lf 7896161310237346398232) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288670225) (lf 819754096684089396) (lf 3288670225) (lf 3288670225)) (node (lf 23623114832) (lf 91270471270436) (lf 23623114832) (lf 23623114832)) (lf 918817891968114712)) (node (node (lf 100615582834835) (lf 112160655638556) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 7896161338824648720460) (lf 1548467) (lf 1548467)) (node (lf 7449976937) (lf 936857581124190278) (lf 7449976937) (lf 7449976937)) (lf 100059853537315))) (node (node (node (lf 11074183301) (lf 7527046280379342618640) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049378) (lf 963864884028997672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 15973179502) (lf 57729796874309) (lf 57729796874309)) (lf 3309863)) (node (node (lf 95118293049483) (lf 918817891967893528) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739076749) (lf 112161729380396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531270608053633044) (lf 747672311913824264) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3342697)) (node (node (lf 936845489248256136) (lf 711654511487467548) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64325255864371) (lf 963869284760207412) (lf 64325255864371) (lf 64325255864371)) (node (lf 1892515) (lf 130853695766576) (lf 1892515) (lf 1892515)) (lf 878296495940796446)) (node (node (lf 7896026205551489900678) (lf 819741997224230942) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (lf 1675403390463148084) (lf 13087014976))) (node (node (node (lf 11208302727) (lf 819734301314039824) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174565) (lf 900819985864507432) (lf 31338833174565) (lf 31338833174565)) (node (lf 5167996939) (lf 882802294390292528) (lf 5167996939) (lf 5167996939)) (lf 3178809)) (node (node (lf 7527046286980976582788) (lf 7527055291976643887128) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 91277957943850287122169894) (lf 810743598894448686) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761493) (lf 114358605185036) (lf 1761493) (lf 1761493)) (lf 3416479)) (node (node (lf 99516071190675) (lf 7895981168451274506268) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 1892455) (lf 13959495760) (lf 1892455) (lf 1892455)) (lf 1597480)) (node (node (lf 1269787) (lf 774706003769131038) (lf 1269787) (lf 1269787)) (node (lf 8523341871) (lf 792710508485935116) (lf 8523341871) (lf 8523341871)) (lf 3227907) (lf 1597566)))) (node (node (node (node (lf 1204357) (lf 6715317483540607893520) (lf 1204357) (lf 1204357)) (node (lf 122606218043535) (lf 918821190502973470) (lf 122606218043535) (lf 122606218043535)) (node (lf 55531042086981) (lf 882790749048438804) (lf 55531042086981) (lf 55531042086981)) (lf 3326223)) (node (node (lf 110510650499205) (lf 954842294296150032) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154485291) (lf 6715398563727063498796) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 114359612129360) (lf 130306155323533) (lf 130306155323533)) (lf 3293511)) (node (node (lf 783713206178758790) (lf 10201071640) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288719401) (lf 11677728814) (lf 3288719401) (lf 3288719401)) (node (lf 999920077649821850) (lf 96767089967126) (lf 999920077649821850) (lf 999920077649821850)) (lf 900827137522073616)) (node (node (lf 17044108140563) (lf 7822239228152575868956) (lf 17044108140563) (lf 17044108140563)) (node (lf 11511025036863824265240) (lf 963886874261880896) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15906676941) (lf 936845484885475376) (lf 15906676941) (lf 15906676941)) (lf 13087653934))) (node (node (node (lf 2483134469) (lf 819734300642836496) (lf 2483134469) (lf 2483134469)) (node (lf 29139809902597) (lf 954849988864278558) (lf 29139809902597) (lf 29139809902597)) (node (lf 1035945575462789314) (lf 11812167728) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 3440927)) (node (node (lf 24740957888523) (lf 6641539518842936737816) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421238059478307651620) (lf 7527091331768779194412) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027423888) (lf 9127264264) (lf 14027423888) (lf 14027423888)) (lf 3440993)) (node (node (lf 114908697059469) (lf 963853891597418520) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879694480) (lf 98962489475124) (lf 11879694480) (lf 11879694480)) (node (lf 942183) (lf 11006705700) (lf 942183) (lf 942183)) (lf 963853888912646168)) (node (node (lf 100615582834823) (lf 116558702215196) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 963882478899740748) (lf 1564843) (lf 1564843)) (lf 7449944113) (lf 954863182198366262))) (node (node (node (lf 1006706695) (lf 6641611572038928285712) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 95661806960680) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 90170355810340) (lf 13490512069) (lf 13490512069)) (lf 3375405)) (node (node (lf 112709673787525) (lf 83571339755544) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488486540) (lf 918828890439909420) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295802005) (lf 7674638242969750470664) (lf 14295802005) (lf 14295802005)) (lf 3482023)) (node (node (lf 12013723795) (lf 85766202261532) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 12214337590) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852597349) (lf 852024) (lf 7852597349) (lf 7852597349)) (lf 954849988058832926)) (node (node (lf 31337759301653) (lf 954849988058611742) (lf 31337759301653) (lf 31337759301653)) (node (lf 12684992669) (lf 891797947497889800) (lf 12684992669) (lf 12684992669)) (lf 69826975260727) (lf 963880284506996808))) (node (node (node (lf 13355835527) (lf 819734303461523472) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663433) (lf 524328) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162635) (lf 1071953478740197424) (lf 59928820162635) (lf 59928820162635)) (lf 3391803)) (node (node (lf 25840603766799) (lf 783709906502271000) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221903) (lf 7896026214343152943150) (lf 131403519221903) (lf 131403519221903)) (node (lf 1745097) (lf 792710503989641228) (lf 1745097) (lf 1745097)) (lf 3441023)) (node (node (lf 86321931657349) (lf 783712101364776988) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 954863183003811894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7047274535) (lf 950376) (lf 7047274535) (lf 7047274535)) (lf 783720904101576748)) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 85221547245580) (lf 12819226783) (lf 12819226783)) (lf 3326211) (lf 116556688949315)))) (node (node (node (node (lf 1335431) (lf 702640715162943504) (lf 1335431) (lf 1335431)) (node (lf 999903581552459918) (lf 86867861569566) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 97926681115941660810297348) (lf 1071941933398343700) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3162391)) (node (node (lf 900799099506311300) (lf 6346382606463792283672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611234443) (lf 783720899605282860) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 5239505895649074839560) (lf 1712209) (lf 1712209)) (lf 3391829)) (node (node (lf 44531361898509) (lf 7822320290746845429784) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605737) (lf 963865984212058158) (lf 35737416605737) (lf 35737416605737)) (node (lf 1810637) (lf 114359276273686) (lf 1810637) (lf 1810637)) (lf 79173293203472)) (node (node (lf 30238247673863) (lf 918820090991345692) (lf 30238247673863) (lf 30238247673863)) (node (lf 499739) (lf 8456503360) (lf 499739) (lf 499739)) (node (lf 1957999) (lf 7305793455477668479024) (lf 1957999) (lf 1957999)) (lf 819754091852234787))) (node (node (node (lf 4630814725) (lf 9664004112) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 86869875097630) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575395639430) (lf 13154345028) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3178789)) (node (node (lf 24740957888517) (lf 86871619387416) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304007577771) (lf 819749696624312364) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 9127657480) (lf 14430150867) (lf 14430150867)) (lf 3539297)) (node (node (lf 97316510998665) (lf 6420178592157042720796) (lf 97316510998665) (lf 97316510998665)) (node (lf 12282405043) (lf 7896125296833490157620) (lf 12282405043) (lf 12282405043)) (node (lf 1892581) (lf 114360350015526) (lf 1892581) (lf 1892581)) (lf 783712100156727324)) (node (node (lf 118209782145171) (lf 7896161312436369653788) (lf 118209782145171) (lf 118209782145171)) (node (lf 1400987) (lf 14362083414) (lf 1400987) (lf 1400987)) (lf 7047094321) (lf 109964249595968))) (node (node (node (lf 1543626759) (lf 95667175669776) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 95663954444328) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490512009) (lf 1071946881670430756) (lf 13490512009) (lf 13490512009)) (lf 3506477)) (node (node (lf 95118293049477) (lf 774702703086764056) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060971) (lf 11543756844) (lf 61026184060971) (lf 61026184060971)) (node (lf 65426780905495) (lf 7674737322161552801800) (lf 65426780905495) (lf 65426780905495)) (lf 3309941)) (node (node (lf 46731190509587) (lf 963856087935942684) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 100064014368822) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 7315693605) (lf 114362363281476) (lf 7315693605) (lf 7315693605)) (lf 107214463729704)) (node (node (lf 1261038683667218452) (lf 6420241643651337650206) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362592311) (lf 698136016963354636) (lf 4362592311) (lf 4362592311)) (lf 1040507) (lf 14227767363))) (node (node (node (lf 1122313) (lf 9664200720) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 918844280247222312) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 10402725944) (lf 59928820162629) (lf 59928820162629)) (lf 3375425)) (node (node (lf 87420906365067) (lf 98966247473176) (lf 87420906365067) (lf 87420906365067)) (node (lf 8781505959783715651750) (lf 918829986595995694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117661972889752) (lf 114358739402766) (lf 117661972889752) (lf 117661972889752)) (lf 878285499884830736)) (node (node (lf 117110136316053) (lf 7895990175650529263644) (lf 117110136316053) (lf 117110136316053)) (node (lf 100617260679318) (lf 13422362688) (lf 100617260679318) (lf 100617260679318)) (node (lf 6912794663) (lf 966772) (lf 6912794663) (lf 6912794663)) (lf 819749693805658147)) (node (node (lf 10478020865789331144716) (lf 810734798640676894) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1441187619047702576) (lf 698139315632504846) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 3514795) (lf 684626310882066448)))) (node (node (node (node (lf 1597587) (lf 711647910256951312) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 112160789856286) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 891797948437413910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3490073)) (node (node (lf 1006739467) (lf 702645109048705048) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 7379508371979579588652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395921) (lf 78074452492296) (lf 53331750395921) (lf 53331750395921)) (lf 3424599)) (node (node (lf 26939175837705) (lf 116558433779736) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477613) (lf 7527091336166825705524) (lf 4362477613) (lf 4362477613)) (node (lf 14967029918) (lf 792716001547780118) (lf 14967029918) (lf 14967029918)) (lf 107212584583192)) (node (node (lf 47832447049751) (lf 85768349941788) (lf 47832447049751) (lf 47832447049751)) (node (lf 1007679) (lf 954873080621727816) (lf 1007679) (lf 1007679)) (node (lf 16040935654) (lf 8781587024572645507120) (lf 16040935654) (lf 16040935654)) (lf 12080144436))) (node (node (node (lf 13221568645) (lf 6641602564839673528336) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 900814488306286632) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 13959913552) (lf 40136939708425) (lf 40136939708425)) (lf 3309861)) (node (node (lf 81000834017446539126980612) (lf 711652312464211992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 963864884029161516) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 738665109437841416) (lf 1744981) (lf 1744981)) (lf 3457381)) (node (node (lf 792713258540826760) (lf 7526983236581629083676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16308953267) (lf 12080627764) (lf 16308953267) (lf 16308953267)) (node (lf 1876131) (lf 108863462883376) (lf 1876131) (lf 1876131)) (lf 10469531676)) (node (node (lf 118209782145159) (lf 963856090620674076) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 116556689047636) (lf 4362575917) (lf 4362575917)) (lf 1657384043480219696) (lf 1597504))) (node (node (node (lf 4764917767) (lf 810727102059282448) (lf 4764917767) (lf 4764917767)) (node (lf 1035923583015338118) (lf 12080021544) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399305) (lf 936839992360697894) (lf 14027399305) (lf 14027399305)) (lf 3424565)) (node (node (lf 7526974222789667537028) (lf 7895981166252251250712) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 25841409253391) (lf 963864886713696300) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134423) (lf 7674485122781442850828) (lf 14430134423) (lf 14430134423)) (lf 3342711)) (node (node (lf 29139004465157) (lf 6641602571436743295004) (lf 29139004465157) (lf 29139004465157)) (node (lf 846776247694688404) (lf 7822338321638029361206) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 107598678076773038304034852) (lf 114362497499206) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 109964249595944)) (node (node (lf 10268893333) (lf 7527046288075924013086) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 9396248588) (lf 4228309039) (lf 4228309039)) (lf 14093884496544902529086) (lf 786467))) (node (node (node (lf 79790579942186610048679940) (lf 7527172381168909221904) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 112156629106728) (lf 31338833158153) (lf 31338833158153)) (node (lf 12249124497688531386380) (lf 1071964473856475204) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3506497)) (node (node (lf 96217938927759) (lf 819738699360550936) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959233624260750) (lf 95663954591790) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810643) (lf 9932570644) (lf 1810643) (lf 1810643)) (lf 107212047712272)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 954875276826345536) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282128667113555558440) (lf 90166933258276) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 954857684640038947)) (node (node (lf 846763051944411276) (lf 810734800788160542) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 747682759824424974) (lf 581699) (lf 581699)) (lf 3293449) (lf 7526956208386795044880))))))
set_option maxRecDepth 524288 in
private def p23720 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222f7c5ef001139b60f68e6c8ae3016c2b84361880e0d82131c22504c508de2ab82369c6f018471b46678502199a2f1c4050bc537de0398df682a307c40a8429f844e0a7a12ec22504b907fe0f681fe840307b4100420783da081a126c2230499092e111824a848f088c12342498446092220fc405083d10962028424886b101c21a434184520d02122c2230489084e0f78212843307bc10c421183de0842210c40508411076202841c9bcb01d46f24dfd880a37f26e9c5171ba53a5624684209d270ecc1d783729d23069401042d38262025a12ac56f043a38ac12a42cd859a0ea41694e8f88a237d2746c18100360372745c0691d1315e46fa4e879cc210a235cc5610d7137261f58dc88c5318a41d186b50ce13a1635685228c9319d43244e6784ea399a741c1e300760262740c03f08ba0de230cc2750c31026603380989c5738ac2bf4dc38a32370a73fc6ad0d2f1b9c34b4e7d9b9e0fc26f3c0751bcd105e1fe84169cf7087412a4e67843a15bc7334e798ada10a273bc1130105395e10e8e569ceb15bc7324e7380de10da738ce2f00fd17262ac84c30b91182637186089cdf078c737466d8dd619b41d14e65843a09bc732461b8cea186a04ac1e300760252737c03b0131108e20284229cdb145410046178dc6185a733c36504a91ae620280450d71397e2a2854700411b6e16a810886d70ffc1b585751cce397c34746b9892610822b8c57108511a1e37286b90a6917b62f6868681131b8c36d40878b061652000c08700020222735c5830b4139a6311862c853b0a741dc4e67843a15dc12a4261844a0982732c2d904a5190e362857e8c330d941a686430c31398e26781829cc31a143464e5f8d52191a72ec6010cea1a442144e5b8afe396670d86c09caf0b6c129463580ea18d272ac36b0c3133ae014802519d515d62ba84d708551b7672680550d8a02142ffc6a90bfd0de60f0806501310dde1bb83ad06f1199e10d86668c33087430c460d8dba1832364c00b038118662b7805d04a910be203842e88671b2430c436180de10ca1aec361074e0d720e3c0390126004c07041c3838e00540e14e539ca63954697827f1a9d3956141828b1a55394e65b8caf050232a2728c3db0bc9393e0a581809b87006c0648dc28cab1b3c32a4e4d8ada15fa131c3ed07de098a725c3eb06e139260a581c09c8f129c2508ba29c8302d44d546519c82194211bc21b005e0aac11b4e458296061a721c0a301c1390637386ec8ce70e8c34186729c7f0dbc37786658dc21992102c1ed040938f605180de9c7707cc0f680de897312e42e146d38dca1b4a71cc227052e0082714c0551c5138de2bb842987fe10a236ac6c90da938d619b83b89c670eac1db82c89c6308942bd854c9c5f16942fd4e2d810618e631c86e50bf938ae2d286c09c530ffc21480830d171a2c37185fa9c4f129c41b46998dc21a62712c40508ba00fc2114e2387b20fca710c6ad0a49387e1e083f4882b0ff420a4e1d8c6e386e371868a9c33140c28684949c2f086c11b4e1580ca025231dc3fd0aa2111c20a46078c0e18ea709c2950771199e1a48553006608e2321c38f0c861b8c33340e78296060a071c0e3001a039a6e0c3ed1b8117962f285249c2307ac1f081930415383e29385e587ee085635986b50cfd062e0f78214830b144c2ec409d830a003c0c5409b813a002c04d45e38092107a242c0090bca178a053c0a7090a0382706c5270bba382e6d986aa8c3b1b8430e4e098aa608da12fc22504bd37de2038df69c0f08942be825e9c0b0cfc1dc4e03866e0dca700c049030d19a66fc86688cd71b24335425b844a096a6ffc4050446012c01045ed8bda1b5a605cc0b0a1d37f62b2804b084137ee35486869bf31b9431c4df789c6114c21a4641829a0ee22f8c5f10c8102a60f980a88863101c2184df5880e10ca6f5c5791bd315f417b4635880e37aa2fcc6350a4e17e435b462b9bd218aa6f9c59705f537c635585269bdf158c2ca4ded8b06167a6f5c57d086537a637586aa82d705ec0b5802082e714540b94437880e10da6f3c4070afa10da6f2c2250afa098a303c6dd0c0d19862fc86608d0b1b94342469b8dd61a6a6f1c6230d591a7e37386508be717cc34f4ddf83da377a308c5190c21377e28d8dde9bc300140008551082a15fc34286e50d85041e0f781f3020d377e1e982049bbb1b2c2dd4ddb852a0bda374c5430a92167a366c5370a72167a365c6e90dd61b2a2fac5f50d9937661d982fe9baf089c11483b89bab0a541674dd387a2164c2ec4dd184d634c26e7c6790c471b9c311465d8dce19726e6c4090816143a6e5c32907ed372619b8dc7852a0f241dc41fb83d207ea422c31f065221126e2c3cb02e20fe26e1c20504020f2c0c34dc183de06ac10a4dbf8c6e169637186428b4736bc1c8410d8b4615042d2410b8216004c0864dbd8dea0fcc340c5f90d01196e367865a8cb31bac32c4dbb8296008210bc1ef042d36e60f5832907b60fdc1068db78cee36d6375862a8c671bcc35a86329b671bac3744db187ee36be37486eb0ced18460f680db079e08122fbc3d9078207a418283f7016219fc0fe83fb8bee18a2101c1e9016207f409386230dce18420b9c1ed02e6080a1fcc1ed04050e461fd839107f136b60f483c103f536ae0f583db041536a61c183d707f1) (q (ReplayFast.packedGroup 6 0x3e26144850d0a12140c28586e31dba16bc029804f190e317435a8c049f0f15b47144f859eea2f6a7c1c125023e2fb2419c10708a630b44198f818232047c5eb4f7f84fa3b4a7bec48b010d3dee02a842a9ef307c40f68047030538c62c18e309eef15847b54f7583e207bc27181c09ee715442a98c67009631327b8c56b0afd3dbe11e82c89edb158422c8f6b8916108272fc1f103e6397a7b2cc2d1eca310a7b4c4531d113d9e04f8115017d2b2661d843d1881258e01f803d007607b44b183ab0a060ed4285835f09a22a840b18ac89ecb16d46204f638872112c2618c849ec307cc0f782f3021d2ffe5ff82dd05b2318a5ffc50d0a12140c2858bff05b6302a7afc1f303de043a7aecc5b05b2300a7acc1f103e63d622b8c1f303de043c08382d5022215c27adce2f01053d6612482230a7a00827abc3db07e93d567aa827d04e2312a7aacc5504ca31827a9c133020d3d4602a856d0aa2190c0414209832a082276bc57d00ea3b5a7a7c0bd03f93d36113822505e93d2e6ef80411e513d260da81bb00413d1e18c807b025106f61f6851d037a062a7a2c3ed035608427a1c51d035a084a7a0c51d035a062a79fc3ed0372084279ecda51e77378c2924f399b4a3cde6f185268c2b14a409386150d6d3cd606c82069e67083415ac62b0a490ac615a8395056136961e380b103f933666d28cd9087e369a798c4b509913ca628d8f289e5f05c41ae4f2d877e0c14796446d8a36371217ec4f908da131a0a3c4ab028d0be617e83af05f13c861e58f209e5b0a3c1594e939d260bda27dc68109f51bbe37785da9e57034c6ef4f2987a60fe2793c0d304013c962ce8f2387d21772790c17103fd3c7e24e8ddc9e3b158c1244df381d237ca1c9c39306d9194e1e1833506fa08b41a8865305693c6e2b185d88cbf0a3c18482b282e70f4c0b946538cbe194a78cc153098d392e12b8e4a9e2f0f742ed4f15870e388a061c0cd01853c4e1c3832507e53c462ce85dc8187030c0104f0f866e0d6a786c56108453c2e0c683768ccb19943174f099b661772783c4bb02a13c162b1824a9e0705c41ad4f0181a2377a77fc0d103fd3bf60bb835a9df701b40104ef98b3a377277bc6750a413bd606a82ce9bbb37742ee4ef382b207ea778c35f07660b2a777c17d07f13bb62e985da9dd70f0c05e816303ed3ba607f82fa9dcf03441024ee580921af2771c18d06e93b8603984308cd33b0c1a586689dbf013c08c807e8693074c1a48639000136ee0358dba9d7b3af408f8e2c868305341a04edd8052047c7168ed2898701bc74444178986105a35ac06d0d693b6e36282e18ade15fa16fc553005215bc02785fd0bf637e42d2868304721a947508e7b066a0f0c16f82e10cda193c1594ec98aca3b2213dc27b0ab60d3c03f863904713b660a380e29daf15940258eae8d3b1a7426c4ed5808a107a769c5531d793b462b2804b08493b3e0128e289d9b00ac0424e77804a013c73b4ecb89c6113c3594ec98096108a26ec4e109ba143a321c5ff0c853b1e22686a7808a1a9a762c02b1c51395e2b98e569d870d2c7614e158ae600940898e149d87156c11c4ec1866e0dd2334c669071d3afe2b982529c2b0b8c2b8c0831c5e094a09ac1350211020602785710d1602020f0c1e11c2929de23c8a768db7018c09580a30db53af601782a51c2d0d2601a834904713aee02e83651cf519c634c86709d6300dc21e8eb104713aa675486c2853f0a7c04b4eb9866e0fac1ba4eb78a6e092275ac1a71c713ace13882d914a13ac66fc86c31c993abe130825f049637241244ead831e1782755c56504913aa66fc82389d4f018c0494ea582e23a8e1e5851907f13a862b7827704a51b6e2bb80610b4a1b6c12946b585e61ad274fc3ed06e90af615e80a58b0a029274ec5250c9a1ab2700c14b1c013a6e19b835689730cfc25c429f89ea024a052c0a5053d11de23b863a9d33188c6d64e9787520812733c05d1ccd3a5670d8e369cb715b421485511cb539d63608e4c82db05b40a84e658a9e15fa35fc0310d7d105e2ac84168d8f0664215460f8c1e1b1a704c2d904a5179e2f380f28dd70fb4108460d80ce025a2f3c60d0bcd1b9e03386ba8dcb0524016809f090911a623480a88dc7314c28746e180b20b642b782528dbb15e421a46cf85460d1432546bf88f218ea324c05b0c911af62b084208d23030401046499c6e15dc16c86910c92094a35dc2ed0d6b15ec12f46b38afa10d2354c4450db9080e1e382028d4f101474a42d380da0b4a352c04f1ce91a8e0298e6486d701841b5457587fe15d2341c21b1c1108360f5820c8477086c11d4239843608e20fec1e903f907de0f481f683f307a40fc420b83d6082a104c1eb041110ae1ff842a84a7087412945df8bae177a2edc5d70bb517762eb85dc8c2b1a0c30a46758d6a1aca30fc6b50c3d17be33a85ee8c1f19d430746018cea18022f5c6a90bd51a3e354868e8abf1b3c2af46138d9e184a32fc6e10cbd1936373864c8c971b9c32546938dce1a4a337c6eb0cdd198e37586628bd31b942f446058dca18122f0c6e30bc1157e35f855e8a6b1af429a46a18d7614d227dc6a709f519c635284fa8cdf1a8427d464d8d4613ea1d1c6710745192e33783a28527193414945e98c960a4a004c5e90011179e2f380088bc3178400445eb8bd6) (ReplayFast.packedGroup 6 0x31524b1c563058e09223c6cc3118820a041438c250ed230b23b5c48f1c7504ae083812b0262023a3b4c03d0ecf0b0478e4763876e0eac0f681f301be038c02182ca8ec3010406e475f83e207cc112807500411d762ae80371c5a385a3aac28b03a200023a9ce5f1be91d462218f628e8b36dc1fa473398da111463446fd80ea381a1f8c67907e119f632a867c8a8f056c58542d983e207b4731427b811e30b45ee8115023e2fec0318bc6811f3d9413d808f05b211462b0803f08b63daa16ccc41011e09ec61683b707561d14111822505923d543a8873908a20a947a9822517c60ec47a68bd705b21d52228c1ed0e66151c1118be1017a02c43b086fd095237d4228875c8e8b1d4c1d583b704f61d1401e82c91882023c616875f17ba30d4152845f147e2b2474485af188d1d7e01e8c248ea709ec3a2803d188230b413e8c248e8b310461681f303e200843b382871861114621e8c5281232b2461a408f811e322c13d8451044a3ab40478c7b17da1d8c61681f103e61ad460381150ea600f40108407190610f4048828718e902460f881ed03de1cd43a286ff0ebe024438f878d0ed213940e0876b032a30823c6c4bf02b63de46094753811e2fb461684510ec61ad4603811504f608947568c7b0a1a140c24a83b7075607b428582c90f1a34b413e8753148200ec7388a3f081a134452244798882111c63c408f985a16dc228850d0a0609ec1128ead092a30b45e88123076e07c41d581f318fa11e40478407004200f401d82c918aa30541528962811f3ab463e81f103e6321421d87d31732220c047802097a32fbc422c5b718591d8e61f8c2d04f611441128ead03e207cc422803d00421d8c61a847917b91d8e2868503092a1d8c19287b8908b30b413d8451108a089475683b707560b242868503092a2b1c5218bd108f22f8413e8bee97a331f413e8c50908b0a845e888450f1929de5f782a518a921164228bef0b5a2fc2422c2a50b62315a3c6cbed054a34b239ccc9517d118fe3b3802088a318fc422863f19d60eac1db8c17059209ec6168f550e7211443718bf288a311442614739985a09ec61f8c1707560edc164850d0a0612545ee8c351882111c53b46e38a1a1424281850b17d60a94371463f87560edc60b82c9187e09ec6168dff0e723d543b782a50f1a3dfc31f8dfb17e61afc7ae4bf3807e1d4a3c6cc0905b231823b7cc4b05b22ff239ccc2d1bfe0ec41db82f519d60eac60b82c904f607b45f985470ede1ce415280bd18a61e347478e1897e730fc6168dff07620edc17a83ab182e0b2413d8ead17e63d5451c82a518a2111c62a4ead83e207cc202803f00412fce61f8c2d1bfe048c1d883b705ea33ac1d58c17059209ec28681f103da140c0f9849517e600847aa8e7114a137fe1d883b705ea305c6168be317ae2f8413282d914a533ae1d583b7182e0b2461f827b185a14342818bdd1bfe125453b8441087631f253bcf55024607b46758e7114ee30d2738c08f101220d405e882899d73d546754dff9eaa00fc675cc25054a1d4a422c3b70762211264ac2a518a1305e61f81f303e237fc2868503092a09ec6168bdd03e607c4111803d004237fc61a84790ec630a41388c4097e7101c61d475383e207cc3a8875300412f4601e8f58979f020c7178e56979b014c7388e56978b04fc415427b84f63102439c28518ed211617b8f5e906700940158be88e07211443946078c0e02fa36ec029004a2f8213dcf65076e07c41d581f3106609ec36e87011bfe0b247be470188723a243808449088a3e52380cbcf087a2f3236ecf6504f6160c4198439185a0edc0f883ab076a142c0f98bd5080a15846ff82c90dba2f145e48bd1054a11040918bcf0af2130c0a187010b86153236ec3ab076e07cc0f8883317aa37fc164827b087230b40f78289089611147c18bed19d634b4641821b054a3b4c26186dd0c6e18fc0a18c0709c617fc3818819013e013c6108ead1dbd2f565ea8449089631ea5eacbd1088e2f3213dc27b106630b45ea844b1f1909ee4198439185a3d941db83ab1ea20b247c48449088a305c5f08be917d600a42458ee5021e2f647c08bd717e6013c13d81cb039a3e1260bc28907560ed42d78c5718fe0a942458ee5182e32541af834f14753e265ea8c2c9ea320cc6168f5117ab16bc5ea4f5183e607c46ff8c2d089237a62d78c7e821f0edc1d881f303de043c6f48360906730b45e382891f1e3e247c58025023e3d444198f871f2d20ce7a88bc7185a3e3c14483b7076207cc0f78453106637d42be82f7021e04fa7ccc04f00a237dc5fc4f978b5e321a7a8cf8f03e607c47c48dff1ea23e545e38c2d1f16047c0128f6505123da47cb85670af631740298571010630142fd85a50d493e5e2a885830b4232242b58643004a39dc0418c0500a60bcc62e4f959ed231e27a8cbc7185a3e3c7c48f8b023e00940f981f11bfe0a2402a80830bfe1b147a88e4d0a9e32027a8cbc7185a3e3c7c48f8b023e0a240128f509f1707cc0f88dff185a2fa47c88f8b17e13e462d78c2c9f1700ac7c54f899f1e30b45e385af1f122f845f880291f173da45f58f911f153e4e5f48f7d8ac23df27c4cc2d0b5e3e3c5e382891f263e2402a8edd18493e4e7b48c469f2304440838f809f1f30b42db8c3e9eeb3dd460e4f8d8b5e32327c5c2891f0d))) (q (ReplayFast.packedGroup 6 0xbce7c88104820f013c7cc8c06820b143428485030a16302c13d8c8c81e30ed462840878002310c04380f1020a008c0158029004e041c2498c34820f07b40f980e5058e31446068561099e1092082c247188607b40f981050b6e041c08880df0ed6037416c82a1058e1a242148d2c820f16dc0828573020d0b66235852b06d5041e1238c4303da07cc641848f0ed604bc0728c0505420b1c0278c53010618e434141059886091c0058041020e0b6423580cf020a1a1429585b706d5041e02180410016091c15080cd020a37e43418c24820b04140f881ef0bfa1a3404180850232072c61d856d0856134c08381c117ee07345fc410583e607bc02a8053009e317460282f302090b660218041008a091c0f680e302220d242fe808300aa31e46088c530aa20b621a4c2471bf20d246078c510aa608e41a78c808693091c2a885731822314c16cc34918e503c61238c4303da07cc634805505b203c404185fd0bfe1a146fc86c50c1218ec0728f731c9918ee235848f092631ac31d8c668c13091c62182a1058e1a0c62640f183da07cc07842d980aa310c0f681f302220b64011802b01be124c63342d98222091c62181ed03e60b6406f876b01ba11ac2498c6b05420b1c633863b189a1a24214c5f10d050b66088856d048e07b40218c4d05b201146338f730ada11ac7438414810f00046218087022210a46348c6f00aa1b7401186088dbb31bc3b585ad18d518262b68247188607b40218c4d0b5a31ac24782d981c60a8416c44298222310c28685090a06142c08c81250b5e302c646876b0016041a16cc6831c3a10a2043c00105b2021c7cb8573848e3e1a221c2c71a590dae247849318f5021e6218023005600a42d781ed03e631fc0438c5685b300041238c4303da07cc39c80f1804603c213dc12f020d03c6015802918ce3134043c493058e0392000c08f010e01b400080f115923162078c247011e021c0368001188615cc07882d904f600945f285af17e109ee2b7808f009a09ec12380830bf61694750836b05b638a4634436b848e15bc13d8e29190d0b66047804d04f631b45f78c61192200945e740f1811e002c39980f108863212078c4450db900062b9808f0016310c00080f10e661e3436e8c8481e3021c047806b00da15cc026827b048e03c416c8beb18ba307c01280830bf6169437142d9848e09ec0478573010e01b403580f117ba15b41238ece8003023c043806b00da15cc1238609000203c66428c6118460dac64940018ae6021c304808f009a002c13d824701e2191c2ff8083000220cc012802703960b645ec40f1848e15cc0438609011e01ac03680f118ba307c371ce55191103c6047808700d601b4026827b048e03c401280830bf6386c37185b718be30841b58c8e8dc7306c2ba8c708c131d446458445190503c65f78bdb17c62fd4222836a810f15cc047804d04f6091c621808701e232146348c0517d6027c36e8e770bf6169430486e118ba03cc16a82dd190e15ec73546dd8896320c21c844910e631e2078c08f009a09ec12380f1088a15b4767856d088a091c5eb8e5d12c514ae2a8841481e3023c026800b04f6091c6218c6d17de30240128443010617ec2d280f1184601c4630821b8aee1a8a078cc4317de023c005844304f601341238025010617ec70d85751925021e2b9808f009a09ec1238c43076e0ec40f78e330dba1ccc04185fd0bf637e470d86e307fe021c16a82f504ae0bec03880f118da31545f78c091846086c75e82a5013e121429589c3033a10aa078c3ff04f6023c02682470dba020c2fd86091c3638cc2b6842b106e2ff45f08c19013e03c40ce819f0eb2178241bc27b011e013412380830bf6386c2b6842b07fe18242fe821b106e30045f28c1b013e12140ce80f0906f091c2b68c431dba16dc7628f9317d91b8e6428c690dc61a0c62947339c66023c0058733106e1114221c78d0886322a41bcc85089611246418c791efa3e5a3c6c445087e3db463e4087848e09ec2b986dd010e1ce47198a430612294a39cc73318d231b463785691c51021e03b85730f1a1b74719808f009a09ec1238c430b063df439c873318da319c04185510bfa1a1420a85a108d614dc043473980ee09ec1238bc51c6609ec03b813f0e711e3613d8247106d15ce13d808f00ee091c0378573106d1ce618488288ae7023c03a878d076201bc1db82f5009a002c1238c430bda29142b98c61189631645f1873918b529162268f768ae7023c026857318de324462b8bf118fe1ce62248edc8ae71b74719808f009a09ec2b986470bfe020c52282e314722f2c39c844914ed2f2e636844918cd15ce2b98e5704a62f261718c00959331842d78c62948b30242248c0292c739dc5ee478d811e01bc13d8077048e258c636878d106f050c41b478d97ca023c0378c0100ea316402682471886291470a878d18dd291621c844910e6319a4b1c08f076201bc1db807505ea09ec03b82470f1a2ffc5e24873891637f23c6c3b1011e01bc1db807505ea310c2f6c5830af21682123cc43048e2f442f6828b051231922f6c87318d90ed60218962848f310c1d583b50bda158c3b382c1008e0d6c12345ed8f1a17b45e58ac917a517b65e4878d148917262f685c897a31e345e34bc998ee0a0c6274a4585162912564c28105162f22522cbd304fe) (q (ReplayFast.packedGroup 6 0x305601d8356921324241c6838314d52426484838111991b962368c15179226cc60a8c3517760f741fb86790dca2b5261ac3c1077e25a260ac3291ba62eec61a83dd07ee19e43118c14986b0f044d94c31821a351a60cce7d03ed1b96058831d077e0f34311869f18321b92614c5870565309633e8f2c97db2fb40874c2384560d62610c58f0bb1307e2578e471a99307625084af1a99306628b8c1898370f3454b80b10dcb07dc0a985d906ba161c3724c198782043c6d28acc982f0f040874c159366043c5d14c1385360ee23a9c7530de93046319820a981f188c18e8c0a981b08ac1ae4c0b8cf20fda604c2291799301e7918df304193016771820a98070a641dc423f879208fc1ac4c01884e1d4a5ffc1a91d212ff6031809697f72fb40fd4bf987920ee41ab823d1c71042e0858cf497ef07c419c8dc697bb040c5ee4bf5847a05d41ae4bf382f23cd232ac0ef07ca0832313c6550c4d2fc64bc825112b12fbe0b4817900412fb66e783f697d736dc1064be986b60d647bc83b897cb0ca469e4be396d20e045414be187660ea41ac4bdd820200825edc53f0a7a0ecc1d4829b06b60d640238bd982ce00825ebc33b0b8517262e4803497ab009c0e98bd385161aa25e8c35906b6011c124461f83ae187c33f4bcf956e0e0c4704bcd867200825e5c3b506bd2f26191831d14912f0e17b8bc305f52f1e1ed83d714112f16188831d152d29461ec8a50978701b41304ac99b9e0e4253bc251061a34ca528c3d715e1258e0908ce290e70cec1dc484581de083237ec6fd06bd20de0858cf5161e03bc51548338e8a38423e5c04508491e3600d81c48edf0c8c1888a568ed732b4699875f80ce096a3aec3a105cd1d660be82068887145422147538d020fd23a8c3ed077115d61e585748e73067c1054733871a0e42380c54d04b20dca37ec3b305a11b9611582b08dc70cdc74f46e187960fe236ec0b51e8d1ace2eb8e0c8d4b09f476e46a38aba3ac2344c43d1cb519260068dc28c7f0f9c78840f180ea03c2047c55b011d18ee1e58f028c730f14779461980b23822149c21f052517a610f85e88c2f073c30c4609878e3d3a20bc3e31dd900d601a84168bb70f3c77345758a2a3bba2b9c0731d9515c613886e080bf017c2ba41078ac6041a286c04b1d55142603a86b289231274293448787ea373c7a74479840a3d2c070444387f20814051816a82f705ec103442987d2176a213cdb51b66082c1b485da87630344790436b8d5614921b2c3ed066e0bce0d5837485bf0e041c842d9832a082a101c321040509ee29282639c16176a12ac3dd0b3a0c4c6ee4239842a149a10ec1ab07da0dc20f3c2f705f6028c77d412b8a320812087c0b303f9041e02182c70499041624384910a1d03c62be84370a3a098c0c540e580a63a82047c34f0471021e1b282548003021c000806908ae03c43a9400180022f1c6208105188603c40728107011e1ae408781f103e61f2c3e68020821f11e4641843d18f5041e0728c41020a091c083810f0b6e320a087c06317f6091c0828c4101ca041c0338065009a29e41ff8247188610f42208c7b18be30842b08e250d72087437084cf17da19143728c12820f31a4635844114f103960788c41020a310c1db83b108a20394047806700c60bd408781071859043e0318bfa820f019c0488eb31851041612381f103e610e4043845f01e23e3c6368c85020a041c63082250c7d041e082864902563022082c06700c631843248c0881e3002c01c808e81cb04e43b5408780022f1a03fc6370c2e0682000c077048e310c1db81ed0762000404384390d722f2c6208445089611245ea836b18f2039400580230082010c3808c0f18a231fc08782fb0aa6300c027811905ba252c078807f179a17f42fd8c5b1bf2185c2be86b31bca08e46fb84d306c605540d08c1c81e3072c0e68f7481cb101c1238c4303da07cc3af876b01ca316c09782a1058e15bc6018c510d4600a46df8682810f31040008c4303da07cc0438845020a008c015802906d603c407282df0885041642280870002310c082810703ce09ec0838407084e1d7c0228f9518f5079e0008087020a101c0f3875f008a37a463341e78002021c4228105020e091c62181e705be32342d78c6a83cf319c62d82d900a6319c601811903ce020a16fc5611d8d079e6338bff05e5041e621836b0156091c0f381ed03e6002c026807500de039471d8429058e04445228c5101062f0c62d82df1805041642280870002091c62183b703da0ec40f98107020a002c026806f05ea10a424785ed0ed6039408882a1058e020c3ae8c4d0ede0bca214cc6b0a12317a082c107108a021c0008c43020a09ee13d8c5f00a610a213dc3b7076217b413d82f4885315bc2144509980e04647ad86a48853091c62183b7076217b42b882f4820b041c42280870002091c1db83b105ee041462c8c6b18de114c0878bc914a1041616c8bff020a013c17983498232020a179c5fb0b4a3a8456442d981d204162d78104820f21140438001020e30b416c807502320bca16cc0751ec23da46358119180d041e1238087080e1d7c000804300ea211403b8c4303da041c2fe86851bf20b641a48f611ed234b434182a11db10d2603a83b707620d2417d86fc869303a408285af04f631aa083c57d00ea020c02781071ec2) (ReplayFast.packedGroup 6 0x3d2c5ee449b893604a267dcf291e96061a675c3d10771338e00d801502113376734863899af01040c04ccf82a60d4265ec3e910650bde1ee82f68bbf0f8c2ef85d3033238fa655c01b001e037a654cdb51b662fa25f6c3c117d932863118c12993705744dc4c9587121dbc31c4c93977616745874c918332320a647c33d06e932361eb83dd16e9322e6da8db318e23c8c074859705fd189e32f86271e9d0b966db8738843b0a3c1ec82e50c96093c199821c99130dec5ba4c8780823a32642c24f05cd320e1f185d31c7e105a640c33d077130b66da8db3180a0ecc5f44c13878a058c0fd4c0787ae0fd25f4c3e9180d1d8601d81808e730f8439c4665882e2d121b7c19f06de199410545c78b8e2c941c38b548b8f0df41c08b2e8217003c00a8092814b042c052851b0b8e1b9619b8c7c86e30dc46a740a58216171c19b80a506af145c63e40a5879a02942e383eb0222042c19b86e506ae03740f9876086af010c02083568dcb042c08886e5095e391c67345cb823632b22e3c111021630b45f4452d8b9614b42e3476198261d8263fc3bf055d31f61e683fb0bb131ee073835a98f30d6c02383588ec31d841ad4c778026002c0704c7587d2082a639c3cd0309109e1f4842698e30fa41064c5b87de316a633c4a51735316e62d8103185f01941084c2b9b8a3a9479084fd042e30964b48e4297d32fa44848c15866234f2484c90916aa244c1c28a7297f3141410c4bf3853603242344be99792090c5604be78b2e03a417c4bcf8372392a121c31914e505e60bc824306b91d4e03882f885ef1d4c2ee4227844e089417b436d8cca0db22efc5d30bbd2f160dc81b300412b36130807105e925a6020804306b9098617d82f50af60982476c00b02111b96372896901662b323e3c7c717f2044c08d8cf0906f309462a46e581623902156c51907962fca052c10b178a20dc156851b079604442ec832d0dca11b42ba8ddf185e34f461580ab014a23b462b8bcf051e2e2c1df8c5517ce19e25e7cbcf158123b619b83ed17d11b9615683cb0a3617642c3811102160cb45e2883703da2a5c58d8aff0dca0f741df8c5511da19e434f8c23182a2bc2611c337184520de0858111178a0cb441b4c55877e0fda317c62f0c3a075a602c3e91b6a30121b9c3ed06e5308e1f685f6983701cc0e24751866e1d425f3c69f1846192a5e2cbc518362bfa327c1d702a63ca22fbc359077208ac14682ae87f70d642b18bd0855b26cc1e6810b0222193c60d832d18e20f1c058828f055a31542fb85d90b0e0acc32b83fb1b4917de14780b1078e306c0f481110a2e17dc0718be718cd31c6085864f18362b041e083d907ee2b8433b8c6f9b6618fa60dc311060e2b02327c10b02222bfc54b83c1178a02c41968ce301c6145c60d8b1b0cf2193a60dc10b152e0f1c311869f183531b631382b28c9f0f741fb42ad878e188432781f718d60ab262ac3c706b20d6c115815318a9308e1998c230559315662a81f698d7054c6064c698a3a0862633c333066e19b41ef8b5485d30f9c2ce82e898af0f7c1f38b7498ab189c1564c4187ca0f9c51b4c1f998a32f41408cc68393079427681c8982b0e0c69e476f9b9e0fd2085c10b182a30b43b781111ba6307a5ebc51b1bbe0b0c2ec476f97ae24243b78a7297af0a541e4833707d60d645f482c103091dbe4898bd714e60f246e485030ede091a616c6e5171530560858111065d2f961e08a7782b607ea1b8c26b1a69042e1e4810b06e222f66e4850300021dbe2c385d886e304440858371117a29dc3b78a73122631545aa4a77852a315c031806705e922f63728dd3170629cc088832709421dae2578d4086e3042c1d683ef07d60dc43b5876f92122f923b5c11114e6244c5aa8c15142d0dc608583eb07de0f541d683c90dca11b45aa8a17133e374c1ad8b8302a602cc0fc86211b6a082c0cf84ed17250ae60d78e4a82170f243b7810b06e234f461686e50ed60cdc1dc835906b622f411e82b9030a0dd46ef80e6917b0f241dc82bb06b1042e3b783d51a7a1dac1f6810b14ee22f41c68a57151a31044e948bd917a23b253bcaff172e310450b410b8ede34f43b583ed02221b9457f8a1701de042a3b5c76b0dca24223b5c76f14e62bfc5aa876b14ed1dbe3b78a73061a2bfa632c25b1b01318e05981f8982b01ec0c983851a2230546574c5f8a0e031c054426f850a0a241378d8697af0e145aa44bd897a2f5a608c3e918223c8a62bc3c918ae317a630c43d19ad18ce1f4863298bf3dbc0494c5d879205e406b81fe98b7024c62b803b03fd3166282818a98af00e40494bf9994233740908cfa8f8f328464d8117199d0dc61b883c915fe1f1c0888a73061a34f4616876b066e0ee41ba8d3d0ed60cdc0388d4305020a2c6948cad047a3ad460a476b849e1dac1458d4286e32bfc3e3811114e60c3453b8d3d185a34cc5aa8273066e0dc46568065182a069c5fc4c5580f60e1465748bd917a31044984c5387d2105c0cf8c1098a30f946204c4f989e09fc1398d26989f32ac1338ca886a70d4c1dc4c1587920194049823d182931361e4823d02f20d5a625c06503892fe61e483b917f205d471c4633852a0bd46ed80e90b2e18cc1064c4780ce0982621c03b06b931062ce88450c6718cc7914c3f87de371a3acc5150eb130ee1eb838307e9)))) (q (q (ReplayFast.packedGroup 6 0x149a254c54b0a7a165413844098952102277dc3c11b413be618a83e71df13bce1f38e5c85c734ec6ba82e319f13bc606882c89a730f1c53b472d8c72304c3964d2f87d20b623f5c7f10fd6105c3d847b984ea34ba3c7c2811a711cf62ce878e8aaf1cf43dc87c10e4a02cc2ab47a58f4a1fc2748c0ff1d213b1e0558144881310242028ec69ddf0f6c7144ee787b20fda70fce1f0a513b961f48e068c4f152c29e83d31e0216542ec4495878e189a06dc409080a146406d84949dc7152c2a2859e9d8f14647634da78966369a388c49d0e213b866568db71ead3b7621d8407080a355c6af843d1acd3b6625387149da70f0472d4ecf9e6e304a387c4a709461c3a43fc49d10fd369e20384051b4e336421e8cd5888a33526d3c407080a368c6308da68bf317e46564ecd832a0ad2765c21507e9307e60f86ac973b13f42684279973a09e26bec22d062e35f2763c0d3092930b61988c2c9d8b0cdc7594ebd8a32034c1034eb58a323c9a759c3cd06b532de21f8cb69d6307b428d8dcc9b9f373c0fd4ead894e149a755c49f0a4d390660383f507ba1ed22abc15b1c810a9e2ab82a69d430fbc7a04e9f89fa0fe23d2c7a518261d0a315c3e10c553a461f782168877101c202843b1aaa11046ac443b8876111c6b04c6188923182746c32907213a1e10f82210c9536861ee83f48e23129c3884d9d893a1f4a665c5830b0a0bea5fec5370a8216525ebc04f0236112c04146c78b4a386c3638e7a8aab2f5c66540318aaa00c25ccc49d17312e7613e82790502363a13ccda104f2367216dc2db01c92c0e22a813d17f910565ce8b02806300c420a402780aa009c0e98084850704cc1414e7f827a026a5cec59d173939c603a8f689cbf01440e88e5e8b9317042e44477805611da735c43d006939a62d38d72824300940908082882b11ec20a4e5f88923b3272cce591cbd398e2718ee0854f0a9c70b405b80b639e25e6c0671799397e2a8843d1c9917261a685c89cbb16743594e5b87b6383a72ac67f1c9719d42924c4786c6311a11dc037047538267048f169c87149c705842890ff128c253887e9c833cdc0fc4e3f9e6239fc2914e3b83260f8415a4e338c7239a416c4e2d866a3242714c31f18a9389619b8efc9c3f16ec2fa86b09b2f0c7c1f94cd1878a07ea5ebccd1089211146cb464987a22f5a1dbc1ed0c91023e019808e87570edc000858707560b3a113c0611cb9079e11381e686bf0f2c5f78c0906bd38761f18ae899ef0f0467b4e079c0e149264fc4e3193d38661ee83d907ae2bca70ac3c703f9366e5018417143136663048aac99ef1dbc0fe483181de20c2656c3db05b1325e1ed8e1e90b3216440d411d8f8e046408a811d193904960928123192d327e039843481bb004c00580dc8c5718ac29347cb8c42188c6da86ad041a0474293449389261f2a2e5c5cb195a327c0928cf699a3366421f8d9a8dfb1bf420f4ccd8782383a665ccd1199610f46664e0d878e07ea704cef70de5098e13185269c0f3c243554dff86220c7454c4df7875a0e941ac4dd787ba383a6c3c529042a0e426c1c01b001e03826bfc51b0bb135ee1ee86b29af325a471e475987660cdc5e144bb87961d620b6c4bb02d91d460f78750890f0f1c2434d2b858e3cba414cbef07f109b6136882899eb02ac66dc3c103f9334e02a8688998f37f42f1835c998b146c6ef80a308f1258e024835c908726845c280b310f91bf602586fc84e30f342ec426f92c6210a136c26f04da09c41438cc484db09bc663826d19a5330e1e58c0906b60d641118bee9983063415a4cbf93ba182449e40cf819e00820b6c33902d92166428873910b132b62e58119023a32d264ccaf712de043c429437186e234aa5ecc04117b1307e3118608947b0f24778441d8ac210723e5c5610f95044e51e8c1f0226339a627c19f0569044e0898cb4983f045c08d8c9897fb01a45e6c03d012d18ae315820a947b33dc66d8121193d172e67a85cb1a810ad615a820a850700f45fe426984d2313c51e826b0506307a51eccbf04ee35e2134ca3d04d2099c13f8c1e84d3361c1348cd2947b35fc6bd827319811bf61e4804500921bf2183cdf7060d258e4b18ce7023e32d24b1c123024a3262421cd4112c632b2414c8291b02360c1458cc2905320a46688275199120a613b82731b210c0e414830286330f2c0f6830d9bae2f341dc430793ba27ac183881e86070c64186830314790c665488a4f0632214a414c843105104ae069812a9bef37dc4eb8311103137de182831d103537d61ed8de98a4e18ac106483187ca3cca181c303060e20c26eec4ff02a128e61ed8f32905320a441e83171055210e18e8311064628e23c6c0130f1920a6182830b10510c36186830310852fa66d98db5052a0cac1f58be89bb714542ed475d8c12373c62a46518cbe194431f465387ba0f6c51b4627817a162431346318b12194a1b6ce110c62196c2ce830f04a21d741f4819306da38420d7c1af04ae0dda2e3c5c714d6298c1bd8a729b87035c0b781fe91db00344764c4b8216312a6dfc03d012536f6008824a86df0cd41f0836e9a533ca40b28d291e89353e0f481eb128934ce28c816f1a65350e6de841682f714541e780d702f521161f388449937056464d4d3587d630b2148c0ab1bbd02b614880ad056534ce06c82009a53) (q (ReplayFast.packedGroup 6 0x21a3acc3050eb11b261de86c88f8b07bc61f47c18516397a3dfc44718c11ee61bf8e2c8eeb003c3ba455d879a389202dc44100b5115628b8c208477157411d43df88aa3a2a10ec30504390db61ef836c810f09d4043475987b220da37ec41d0df91d061e587408b870eb43ac433f867e170a3dac3db0a891ec676585248f5b0f442c98ef48f530f3c7784607805e181c70b45a38626168c79247a59ba234ea08bc3c107b63b4c1fb811717d51e8e1e08dd68f430f045fd479b877a1a423c7c3bf1bad1dbe1e2810e8ecb0f043ab4629894e39721b9c3c10ede2f9216bcc7117ce3c8a114c3d90bc9089628d8200838336cc33682d70bb900763148eea802f089400b801d045207041b981c487e33c2c10543718c960fc2133c76506e2088c112879b044a099c3c7479b8f72349a1b8c22504460dc21b7c37b06dd04962518880823b1f1c08e81251946047c66f4789816a02cc4b54785893a2462387c2fb0e1e0bd23c1c0130016037a3a2c74504151df60598cf689f311f427c84c68ef70fbc07f82108ef30c1471147758036005439e4771878202c46078e1488770a5421d476d852a1c94195843b85ea375421d82c88eb70f046e78efa8c5f0f74162c3bd19290aee1ed862f04150aa61ee827a817f0aec16283b880830aa405f4011814601040084701842e150e1d282048a83150419b85430a6e1c023abc15907122b240fb4349809e0d223a6c06f08611d1e2b88e2f1dbd046e6b68cf9023632ea3a1c4930bb100460088dba8e830044414473d8022330a1afc01106bd1cd60088c08861b0044186431980220c62398c01117b11cb60088bee8e5700445e2471f80222ffa38dc0111a511c560088bdc8887004422141e78022079a387c0111c611c0600887008e1700447a4416b802205aa061c0110185190e0088e388a9b00442a640218022008213fc56f00a6154c13f80290e1639ec321808506fe3aa417046438aa6190a385c56f0aa609fc715470980d23a3a039c14b03be138c60d80731c920fb42b98e03099e077c700470786f6301a382c38319791bee5dc859d16191bde1ed83c103fa188c3e58c0a8d930e2477046918652129c70740cf845a0ac2062c011018a033a339c01101961a4229ecd11195e073467f443b8022158c7184409801e1b22203c4a3173110161c383170721007e19183908023007c27a801086eb0c9416f40118f9a004400f84ed0fc6102421d85290d560dd420287bf0fce0f743f185290d5636cc2ee873d17d21eb2202c7bf0fce36cc78b85d30fb90dd63f1843b0a521adc34087e70f7e0f74714877c80330ef4789401188721f8c3f383750032004438785290d6e1a0420286fb0ce61d1c6e980971b4d10163df87e30fce10e438785290d5636cc78b86b70d0236d400f84f309da101c2028dab0e2a14f46e984b30fa61f643ee840d09ae368a29ec6731b6a211429e46738f7e0f742a2c31d18a914f63c2877118a61de4205c3eb185910263a68375881610243a087e3003e13b420485250d5636cc3df86ad0c461adc34086f707ba17742eb81e9078236b40fe83f702a602ac180854507da06ac1ba8ec106660e9c1d98673054614f4164877518261e0a29ec53d1b7915163df868107ba0f041fb830103d2175c77185450fd6304c3828eb306660eb41d9867305ae1f7420b8bc30f111bde3df87430f4a0f046d683cd02a60d6c19b87b51c820e043b64409803e13b437b801f1e52077c28d87e3080e10242588ed91dba345c6b68d5f09ae1f3a354c5510d511c163d184170f351bfe14a851e8df303fc7a246f789ea007a205c4f3003f007c3f140db87ba0ca47074091894e0ca46c3401f8f7e024400f871b0e62129c19485290d6e1a041c8838d0ed9007e2058091003e1be437b80db064a1bfa06dc1ed07ba036c29486ab0d6e36cc340863f1b520e4471487070e160e243828dc90e11036e06d87050e3b0efc2f2440b87ba102c3be8711863a1c3662a85578cfe19d4756440b86520f7400f840b0a4a1adc34083f7077a155c0f6872b072236a41c687571b921d6a2abc3910e3a0e3439a40db892e036c388440b894e14a43558db30e7a177210ac525042a3bea00fc09103ea102c00f870d1e7a1dec6e987110aad007e1e0840b0122007c38d87310fe229dc31186ad1d59007e1e081f5003e0044205818301220f7429285e50d5a1adc31186810e5a3bec3d086f706461c7a3d0c3c114ee0e0c3d08ec50f61102e3d484050816144c268852502a61ede74c86ac8f53024438684ef0f6e3b7479e84b31ba61dea3c5c0ff07de1c9614a832b05f5189e1de838907e9147e1f78ee88953128c77940918122147c00f8ddf19f6146c78080d30951152e28e8e908a3f024428a84099bbe034c31340918e821f8c2048407080a102c28f84e70a4a1aac35680911b66188c2a58dad02a6144c268454b83ea007c008840508161f143e4851309a2054c0c0841703f618fc3d483c70f1637243bd451f83ea1024203801f002210140c1851f0e4a1f040ad8d011a0610f4683451f88121f8c21d85290d5a188c0fa8d9c88131f8c3df84090f9a13bc275851f0a4a3ac477e44099b9a13f43e684ef0a96102477e85248a9713bc2a5801f0bb612a467d4dcd83de3ac46e685170a26152e2a58efd8d5a188c6cec72b0e822f943ec454b9b3a) (ReplayFast.packedGroup 6 0x3572013ca791ae2009c69882811aa5009e0138d3b1ae200a40258d4880532f346b886e700fd009e6b8802704ea354a013c0271a6200946ae8d71005235cc3b48d49005e33e42a885710b4a1b04170402f805235cc0138d310ed2352409982831ad900a60138d31007a35c40128d5d0b6a16cc6a48d6d160604f473f8d65012e00a4342803119d20afc63b80dd1d4a0912014c0610d1a39e2013cd7104d6009c361804e804f00a46b28069005e35240128d5d006e35c413586851bf214ac341846b0542017436085a500be35cc5fe80271ada1afc6748039026e025a013c24f07be0d8467c8059004d017e6b8826b004a357401b8df90d061a142c4852a80bb35c4027c0251aba1544170403f804a35746b8826b0aa21a3c76d40338a921652014c0251aba35c41358e591ae2018473c40279a7635d41718ebe804b35c40128cbb08ba00a2012cd71006634ec0138d65005210e403b803f1ada009403680711aa633e408d8d1d00b61a2c3aa403f88b200a2019c2770ade00a421c8d771cca1b0470d84391c6e113c6b2402780ea00ca012c03f1a920a240198d6500aa15b40148439004e33a4012811f025e020a013c02700be0202020c28b1aa500fe01f86bb1ae900fe0148459023100ce014844d1ada124c014844d1ada1aec2db8d488053009c0248d770a9e00cc6a9803f008232ec0278d3100523b0c6fc86c300ba3c346b985a71aea01947268d6500ea3a22032c445089635947388d6c80bb133c013404f804e133c7644041807e3a0c013403f804e35dc6a9854f1a76133c7648d310082017413f8d1d1976077401f4041804e133c7648d311a76354c0198d77008232ec22280291aca3b0c03986371a3a169473340419a76009c2678ec91a6200bc6a480491e1a35cc6a9803303c600fc68e8e670c8a37e411b8ce9026e026a01fc049084614fc0a58065004201242f183b701cd00ce6a9802700920a2c1408275197634c469d80990aca3b240bb824a804f00cc6b28027014e34740278d53008235246b88d091aee2f5430b8cbb1a7600fc373860d00ff35d409e8118804f00cc6b2807f1aa635c4684843908ba32ec1458027025f17fc3628e651aed029e02780331aca354c6b88d0917aa3a0465d40339aa635c46848c49089e00cc6988ed71a7635dc30b808f9cc63472019c44f1aa601046a48d711a1200cc140808f197600fc6bb80a71a3a185c0e78d3b0cd215f462340a783c2327c09e8579092635b2047c07f1aa635c40538d3b011e09fa053c44f0c6901fe6a980411a9235c46848c490ada15bc2b48d651a7635d42278ed70ae6142437382ed1a6234742698cbb1bca199c02881cd02920d8c03f408f887235c4135824f008235240298445089635946b680a7001a002c7b4808f0c6e169412982d5026a0b8a047c08f1a11029e0208d49189229146b9812f05420aac67486a7091a04ec29b8ed518ee029c26684dd086904be5228d731ae209ac684803318921a0c31b85a504a60b5409781398b4e35d2097c5790b4210bc29c84e1084104662d68d6c81cb18d469d40a38b6635b2025c2871aa501066b880e51ae20104698808100963db2027cd710a9e35da020c04119f200bc69d8d710d6a028a020cd71009e010465d845b01c901060278439008234c46b8827d1a1200cc1a485fd1bf2023e0478d76809f01046988d71023232ec02785b51ae61ae467486a5025e16bc222800b1aea3a246b24119807e04bc08c8ce8825f09f42a98115013e0a9430385b508d61af46b941198d720202020cd711a1201040168ce9076a02062da8d72808315940258d711892020465d804100ce3abc2bd80a28083020465d85651ae234ec2b886450c8e181434781191aca016c6b6845b08a237f43538d7308d633a408a809f008104666b887090af2028a040cd711a1202040e98d52810304e4040812f1ac9020609c843905121d1c69d81190b6a02046b98d750b0615ec2cf413985123b7c2fd8e1b0e8e34ec6fe86351aca16d402d8d73091635b2031c3df014500be0998d6d00c632ec0178d6507be35c4051c5af1ae9018e6b880a31aba00bc6b285b500c616bc6b982d50bda35d2051c053005e35941328d710146395c2b88d7519f2130c097c44d01cb16dc6b640a3805219142d28df90a863dfc153843919d21ae46b9406380a6099422480e50b4a150a017cd71005e04cc6b680a31efe3a5431b402f9ae215dc1328439088a110421e8cbb1ada357401780a3007e025c7bf80630c6e33e42d28618814735c467480a30872111421e8cbb1aba00bc01c848d012e1e0c63b8ed50a2a0f3c26783f8814733a42bb806104ca04e465d80290a86169410d80e519f20b5409780a3021201ac68e86c7044e02122a1c0290aa617ec31b80830642385a09cc55304ca39d42d286db0ae233e2099c5b71ae100be2bb8265027204cc6748cf9054a00bc30c86451bf21a0c6b8450f851632ea265c6e71aea354c1408d310ed239a2249c5ad1ae900460088d0889130f4c6bf44838426084427e85428843108421184890906132c287405f899e124a007c00f0016071201ac05f1cc200d204cc03d01311f360f880c307551f2e79d863884f309e469647c987d60a5417a825707a21f2406181f119011f261e883eb052a0eac3b6ce050ed91f1e1e085e4810f0eb4759405d80ba))) (q (ReplayFast.packedGroup 6 0x377a037ceb501a614646998165044d014e1ee8690800b00147a1816f02ca09f2003c3cf1dfd00160d68f411e86014c1d683a501f60fe46ee8084800701bc3ed82230fca1f8439f806f07a609fc3de8003000a04ac2538712800b001410d85290d6e1a043cf83dd0c4e1ca2002c52902a61ab434b87d707fa100c263400387ba054c1fe8401000604d439382650a521f5435b821b0d02189c3ce400382a61f4424f84990e52175c12f8533000e001400185310a4a0aa412986af07060e3430e85d50dbe180430d80830346075213fcf290e7d088e3f0873f00de13b4111426587fa100c132422387fa100c794817302a609943f4421b896e14542728c7302fa12ec35c84d083ff054c75e406f8e7e1f8410d87d100de1c4c1fe8401093e04d61118dde80df01bc0b9806f03fe3ca47a5816505121d3c13f87ef0f5e175c09a42899e52054c1fe840307fe131c34a869b09b21d2c79481651e9609fc3f285d30f550a0e13e8482826b174c09a41ff84360a0c78081eb07fa1e04794804902a630dc0ff428384360a0c1b581eb08061004337828907fa0ffc61b8c3d17be3b442278c27083a0aac622428987fa0ffc0658c37187a113c20f428383d60ff420184010fda3ca40248153098e1a5461b866e84373cac10d4227840a0e9413e82110e0206a4113806884fb03ec13e427f9e8a099c13ec0f7004109de1f78063042107fe1fe8403080207fa132c4c70d2e388210dc7e10f7a086c201840104c9086e13b87190806100419484a70a521aac35b868104360fda13bc4030802175c1ee82770e2501be037872884ef1a441cb8e9c84d7099c1f685150422085c0d98507010a04bc11b426781f63cfa12fc403080207ac74e413588060ffc26c81350be60e74377406f80de1cfa129c4030802149413386ab04370e641cb866e80df1f84129821b0f7a1f5c0ca819904d615d40c687490f321bac1e98f2900c201bc12f426b877a0e24133c40308021ec4132c39d073e3a7212fc3fd07fe133c6aa42538fc20ffc20184db0be61abc292423780ba39b2113c507025d01261e9851b0e86089402484250ac2122210dc7e10fca089c25f84d307fa0ffc61c821b1865089e2eb840308023a72111c0ab08fa1a4c742421b889e13da09ac40307fe04d434e41ff8ce2131a0f1c3c1071239f431c41e186522fb20eec5870911029e19580a683a70c445f641cd80f60e2c0ed416b80c608620adcbcb18e5052e1ee85d7051e0efc1b8413d86263b4a09cceab1bc61dba09bc6811b5104d620084030c9904ce2de86cb1e4504be0428e97015104860b28084823f153c5ea411b877e365a08cc3d31989041e09b829b015103961e7820481bb0eb46ec40c58ba60aa2061c0c3018a22840b18916818b05640ae89a2818725f4479815b1665029e13387c88147099c3e6408f84ce1502042c2670ce5020613380c480ff099c3a0407784ce0d7a03ac2670e6101ce133872c80db099c395406984ce1c7a032c2670e35018e133871480c3099c221405f84ce1c2a02ec26702d5016e13380c280b3099c2a6402184ce008202ac0bf0491014e0ff8201074a13f40c54051877a375a027c3cb025501067088db71b5100fe14782e880630f9c314402f9b6a0fc2015c3ef19d500a628b85d8804f088c010829b0c863adc12f40258292015c2f0401780ae027c2f34011804a35746b88011087210f422384491aca35b465d8017004e352431a8b030f49005e6b880251aba00442248cbb088e35b421e8d6507be35d40148d311606005a014cd53002210e40128d5d1ae2111c6b6843d1aca00bc2248cbb00d2009c6a48635027a34ec04a8d090cce18dc2d28ebb011d009e6b880251aba00442248cbb088e35b421e80631ac9005e2d78d48802300946ae8d710aa200c401f8cbb005600a46b68d53002217f42ff86851bf21b4c36284770d7e35cc6748d771d863994698852f0b8a0d0c0834011804a00fc013802908c235b46ae8cbb005600c46b88bd719f201bc00880531a7615f40204011804e009401f802908c232ec6a98d5d1ae21f0468e84e3005600c46b68bd719f2021409081cb03a633a400b8010805300fc65d804f1aca01540188028809f114c013404b9d3e062a020c051086e138c68e403f807e35246b885b7008235b201fcd71007e35cc051804188be009a01fc02700961da469880411aea1b9c69d803f1ae2009c22b8d6500b633e4177810c808335c40278026806300c40208d72809f16b4025c45f1ad901066b8804b1a92010469d827704d632ec3b48d308083012c0208d488097012c6b840319ae200c42da8d488063009c6b880311a7609dc65d845f014500c66b880310d7604e2020cd711aa6132c28740319ae2019c0208cba804f009c65d8031008235c2018c03100b235940128d5d004e32ec0158d710d8a17fc02e804f1ad9017602e8ce91ae200946ae8027197600ac36186850a5611ac02f8d49027612b202fc6c50bfe1b042d280591aca00946ae8027197600ac6b8834919f2130c1b08d750afa0b6c69d405d9ae200946ae8027197600ac36186850a5611ac36285ff00b2359435f8e771ada33e41b0857d1a76014c0418111095901660128d5d004e32ec6698d70809f2f5c67c84c3092500c60128d5d1ae21544726857f1aca00be6b8856f01c900a66b880250d12) (q (ReplayFast.packedGroup 6 0x34dc6fe8bcd09c60e5a163c49d1105081e1e7802100e605bc103421b9a0a32d46af8d57087e35ac2e48d4c81cb10f4735842b1ef634140268e6f1969017e02f888d00be184420180e5043613a444182c7062b19fc33a849081cb0394201805f0a4a1adc34084ed058f0f7443186271001039630880490a360f3c1a18271097a10041fc80e50c9205a403982c7062910761ee86ab18021ada201c05f10ed0ff61ee862687bf0c4452c439799b21efc66a8da286c30f741f38e1c864708e4485837b11f905ae1f7816a84730e0c1c48b2683631004244414d86460b7a084c1b11d71031e1de870680e7031c0394095867a33aa02fc05f0c2213b404a8b8d07b605342ba810907b62e9459f849f0472189a0a6c05f09da02545c6814d03da249429286ab1b6a19547088b111b922daa0a6c3db1e5233ec0a681090a4a0f6c1e781ed0d561adc6da86810caa38443138b2715ce0fac70941098f3623f204ac4e7012a13b402f86110a36377c02480c702120d0c25e827100fe19242c8858d058e016418ac42d09d621fc25982791ace355c69686a31abd04267948cfb029a07b41f4810918a2149435586b71b6a1a04708862716422b8c1f5831482131e6c47b409589da017c2738c5103da14943558db518ea042430885250d5636d463880e91bbe3ca41b084eb0912025425982c30b9504264878193169e372457c405f80be0ca425386110839017e2768a1109ce147428d8f291bbe3d2c063839700be062c109810906c209c41638df6876f0e243d843978a3a0fbc10b818b036a018a1a0c49f16f900ce1a084890a7600ca1b0c0150016061a18ac29519d50a961c481591831034e0a782f4804b00945db407381ae0082012c0251112129c5c4832901a60ca425383d1054a145c2c9818504e201cc6eb83c1077a260a039cb471e6e01ca152c329094e0a946eb83c113610a962538baf137e08ce79b8c1680e726fc6098bbc804b222403982a51712129c1db802504662b7c1df8e5a84670f6c1e9878f1bae390c29383bd0d561adc5538db50d0205c410583911e1e0da455a4025911201cc01282a51712129c1db8233177203243c789e48467222415284a7076e12bc1988d40846308c411982ee854b00940398b890342222402583610d220ef459d41a18a3605c41388d2b0449009644481a1065a0c5401241a1911218441cb4123834210cc004407380e62eda07ac0f50b36183c2bf40739112048c1db8b8900e6129c069425f87ba1dc2069c0d31e7226c2069c9670f462b7a039c889094e048c5c4807311120edc152892106c222241db870d1bbe22241db89e515be097c0208ab507d6149406986aa854b377c794888918ee39241ef84a71bbe02ac1b0851b083e09c42c382a51d72383c04883bf07062ad2152c4a704be0e643ac8b0680e7222425389211112048c5c483fd076e2b4c1df82a51bae02441c48383168e01cc5b942a591120edc56982a50e190ff61db83df076e0ff41cc8ba087fb2b2c75586b70d020e441c68a4687bf237c48d839989220efc35686b70d3e1a0409b839b1c5109960ae81d6826f02d42c482b2824722241ef8bb7026e099409188890732129c15383611c1e149c1e083bd0d56250c4df89831b6a010463a8991031a3ae21ccc13704ca048c4448911133a28542538b950a4e1aac3568db50c46384463a863916a6063475c8b2c826f048c4448137125a2e4c0528b45137a0ef43ab80b3073104de6e98136854f229c3d1892e826f222409182651712129c09b82a7114e246c09c88f8826f129c0f78dc906c604dc1fe426584ca048c4448b93162e26f41ec81e10733374c5d642659112129c6e98265024622241cc8b071de62eba1ccc2a503c20e62132c2651111048e5db81230806222220fc361083e2cdc210c3890121107e24886910d561ac435b83bd1b6a184c34089fd1b5604a40e88390883b19243b544039712248425381ed026e0a9e29386b70d020a9c1c841379b92149c5b381370d6d076603d838b03b109fe038827e880316442c6805882472edc44484a7065e048a1ffc3bd044d0ff645381e112350ede19083b687e3378c755404b87de0a541e7839f009609dc031806918be085a025c1a502ca012a1efc32917110ede1948abe862b0c541948afc876b0f140fe43a59bc6305a152c3dd05490e7e1e78dc285df0b8c177439d9322260c1be895687330e644df4397895e0e5a1ccc9bd006225da1cbce47021a1bec6b443718b121d621b5c6771b950d8e1ee83d716e50d861ee83db1469009608686fb1a8d000e0018024802f000c00b4009800600221afc0030bdd0d2600185e085df000c35042ed80061a1a174c0030a690b8e00185ea85c3000c24242db9c222642155c07d09350a9e1c6838914c10a961ec8b1880e70ab41e583371e1e2f3c3ba807300c62fca144c31d0f1d09fe5fb8dc9038909965ca803115f9097e56f8ef31529048e308876a822f0e0c41941158dee045c08a81231be9034e6da8c75031a0ddc12b8c05067a034a113c3dd062636c431f414f829e089a064cf2902ca377c7a58277019201a2129c31307b2383a113c0710389088e60f849080071f943f08003080610042eb81e91d39075614d806c83a7054c78741ad84fa085a0d1c5910bb104d61ec81d281b3054c11240d3819203640104083810a) (ReplayFast.packedGroup 6 0xf44374843a83770dfc1324079837601e41d585150a1d14ae29d87fa8a2b0e64400450f80f2243a1d5c1bb00be01e446d40998b120c7c04c42d7863e1d7203cc1bb058e0b5c0dd80790a560e6429583bf063e0eaa1ccc31d073101e616b83dd0a4e1adc3408e2900f20b5c29386b70d0206ec287851500be2ac228ac3291b510bc61df83bd107d0b5e0dd82c703760b5c43b8eab0d62184c36e8a6e85af017c55d4079837a01e20ddc0790a3a3a4420741b58af631a40da81bb07a21ba412042ab8706121a14ccab317ca2582093c6230a1102661df875d0736145203cc09900f222da04cc0790132127429386b70d02017c40088db0f6a243a04cc079081e026448a849d092237d435b80e90d023bbc47180a712160dd4467409980f2049c35b868107d2026446d8e29121d026603c81270d561adc340840f052a0cac5f4829901a214e404c84eb09550a6648788a51206109c77d41278f0a149a04ccdb51b6632a416b82f1028613ac04c40f58782107203cc49d0a5e0a6402f807913d2209c1908399143101e6207829900be158429386b10bea184c35686930d3e0b542b280b50dba162419082b102520aac23f81270b7616fc2a9807908ce03d22b2c29900be27822b0c5270d6e1a0440c881f0aa30f74714452f85320b1c14c855100be158429785268ac3149c35b8681109a3bbc43e45518a4e1aac6da8e110d6e1a0435886130532017c20783e918ea06342a885610dba3bbc537456195762ac431384931d7228ea2a8c5270d6e1a0414c805f10923bbc43b452f893e1ac4309852f15ad15361f58e348a930efc4f04539852a1ea222bcf1904490a66248845705321adc340853909263c044e185439c520f744ea453f999e089229cca1108af124422b86b70d0214e424986ab1b6a3844534453988ae14fc35544578922115c1ed8299081e1aac35b8db50d0236ac1068627031a03a429c8eb91c52124c51d453987d607b41e7829501a21db222bc491081e0a647808111171a1ab434f86ab1b6a0b5463a8c71031a063c75c8abb0f762cac5378589063602ee06780bb002d1106220870e8533103c14c84570a7212443568623093a150c49a83bf063e375c4a3454397ca182427389e28a7332fc241cde30921115e24184910d561ab435b8db50c461a047088dab031a115c29c8eb91dde2582241c4910d561ab46da86231c2211f41f589990d5a188c35584830c120cdc6028ac28a830c5c4a64299892215042a18299085a250435b86810d5a188c1e08be507ea0e0c2738a0485331504207832b09ba0a622a1ca110a83103c24886ab0d5a1adc6da86230d0238442a083db1b56083422b80e9014e26322a0c6ab1b6a38445a786ad0c461aac1958be91342029c31c80fd1662028c6e4453f9b6a38445a7453b87ae38a229cc3db0c4e3bbc4af44838d6e1a0435686230d5636d424184571b5514de1df893488b7116c4d042998d5a188c14c45358c72182455545338c722c9a298c589093a3bdc32b865e8a5f1b74542452b80be2b5a28ac609017a31b2287c05f10910a664fd89410c7222da120c05b08020b3c16682990c86090402c4509932a182455c44e58f12205c05e884c86ab073c3db4341868221da054c643015104de190813682b70f340ad40558ac60152092c4a702490b1e25382c686a70d541a9403f861200fa216c3db0859138e02f8024811f0fac047421d877e0872270c3db0e890db61c2836c85030a0433444dd879222f226dc3d907b627b226cc3d907ba0f6c4f944cd877e1ec2207c40f09d6101a265c05f108d130e1e08226896f0f043d8445987061162259cb7d09322dda24dc49d16f9116e3048ac2881f116c20788e90a4e1adc340849a895b38a4549449b94a6124e192873288b7103c57c4457878236b40e78f56881f3bcc22b845b0a4e1adc340845f15090bbe208840f05dd12361ca8c8506ed122e05c8149002d12164868e1116990076147801c8907182431c8a9c88fb36644c44477877e30ea22fc30b0e6511761ec830518a9116e779892488b30f0460344579de62e32229c58904a91146481837b11ed113e1df8778803b0f1c0f483350039112642b859d11190eae6eb888c849b09340238043044900060008449075511364158835086a20ea1b4c3690c7d112e24e888485c703b407582e28893161c3b141d183a23292139cd4d196a09cc69b444783e21902221c9d51de62712220c2cf0ac60b220dfc257037e0dda054c02100e602a221fc59d145910de3118b7d16561dbc4cc415d82ba0d4629183510cc21ada21ac49d1de50da672586f281df03bc50840e5880209c2044c35b18f2039a02fcdd300be0d0c26984e709d612cc43f86fd1ad6355c0088d4d1ace17042b584350da21b5c70d80891bf603942ea8d5f06d2138c68b44358ab21712219c3d707b22142216c3dd07ae282a087c3f1021d10ae1ee83d91621108e1eb8b6a883f129c77c44038a2e09c21a4c3111dcd017e275805e81870d24301405f89ce017c06140ef81de2be21fccb911662304c4d040c389da374c061402b852a00aa1b3c8111826217a1a6c34d06ce10f465b43679ac21124659434d9aaa35642228cb083470f440d140c3813a134c43f84b31a0a030c0088d671ad635342b5854f0b820d342e286d10db202242f885d50cce0da41b38d2d1a2e))))) (q (q (q (ReplayFast.packedGroup 6 0xf241e081fd14ee02ac18a83d507ae3864216887116e20a5407f832b03de31cc4398440862b0f0429286b70d020fd414bc38d070629b213fc5250d6e1a0422f81d50782256a0eac3d9062617920dcc9bf16e60f041c18315180d060611c85250d5a188c0c083d70a6626520c0c5250d6e1a0431387b10782261a02ac055066e2ee429286ab0d5a36d43118cad030210dc4a387c512f5060629286b70d02117c4ad852502531ab4311843681af0cdc1f681ef19d60a5c1e4827e80ab26d429286ad0c4618e459f4027817601e406b81290222127c0128e090512174c0ea8055156201e405d80d70252075402a8eab0d6e1a0400f8111004a127c1448337079607b42fc89c307da1b8c70181b30372009a02aceab0d6e1a0400f849f0222009470485d314d20f2c0f68eab0d6e1a040888025093e17e419b851b1b9209c4626818106b20fb402a41d5817604a40ea8352803f0e3400f43539d561ab43118c17093e0a244b241d5817604a40888eab0d5a188c60b8079004a127c70485d3131a02ec09481111d561ab43118c170d6e1a0403c8025093e17e406b83370062124c49987c51295009e1ac8f0f18f2009c1a941298176113429286b70d020f7409481d51c520aa42e98ab085fb0bf413841d581ae0cdc05d8129089a110c29286b70d021ab431182a90ba60f740ea8ab118aa18242a0445787660ea41ad41d58a4a1adc34083dd1c520cdc29286ad0c46121421a83cd1d8a31e40a98dad126a257437181d50ea1113609480bb00f20c541ee8e2915a5110e28d8c7c886f36b416dc1531d8904a605d807902520b6c15485d310d60aa42e985250d6e1a041ee8e070b2e121421a8493149a0a54195851f138d0b6e4448f01062a12742488d7b1de61aac2cb84371b6a0cac37f844305b6250a221c3551df60e0c503443795de11644bb412981ae02ec29286b70d0204a40f68dc91e02124c22641818926127422141298a4a1adc34086ad0c461aac6d983370792124c31f8ec518f2054c6d6894b0302202206bc0bb01ae3aac35b868107fa04a40484137815611cc22b40d78176035c29286b70d0204dc249882c826f04dc21b83bf154510de29286b70d020f743d8838d1c5228ea09bcf01026e07361e0897e826f0f743d88129871a297a06bc31507f902ee5c680790176009406b812910ee3aac3558db3082e04dc5a78489079a01e4012848505fa07344ee42fd8ea216146f78be0826f01e405d802501ae04a443b8eab0d5636cc20b86ad0c4611f44cc8ec502a6318a094c0d700f202ec01288771d561aac3588db30c26105c55d8129169e21dc24f8eab0d62184c36e86ad0d3e0fac05a849f0662296c1e18589064204dc70f8615051a37ca0e6c49f1d561ac430986dd00f2009424289c88253127c36e8031149d036634c82fc81af01e405d8025090a10dc43b849f1d561aac6d9841701ae2d3c1e781ed066e372462680d907da380c76080710366190c3a840d99de627aa06bc0790176009443b8eab0d5636cc20b8b4f017601e421b88771d561abc30e86b10c26127c265803115f22cac53783ed03da0a54675833d00f6073406c829507da02ac06b80730252018c12b830105e9061e7228c8f030d132e2658024886f01e405d8025090a149435586ad1b66188c20b85711332318c0a984370ae73b145a745719022207c433863903de1274779885f1b92214a29fc9d51c7629b21d0c2ff17fa37b205dcb8d00f202ec24e82af9712082629086ab1b66158205dc20900f202ec133849b0a421aac6d9863f15f21dec0d980828177132c05d418f87860c6c1c5822d019e0abc05583a10a7d033e18d80ce817712740888a150f860fa42488ef31bd21aac3568afd1b6a1a7c5f48c75157e06340c7858914e20c6c75c80bb165909fe63c806d1d8108265c6827f041214943558db3082e2d3c29286ab1b6618fc57c899901fe088c0538aba8a7336cc207c63f12e509fe03c8bb9041207bc03c899d093a088c2938ef3157e1ab457e832b0c460fbc07f877b052a18e417a827f1659082603c8539172a149435586ad1432103c6da8623041238ec22d80e9014e2d5a29cc0790a7115be07f8acd0ef515b620b898c8aa73d2c2a94561882e2d3a2a9ce451e5114e65c484cb942212161f48ecc881f28645808b95037f0f94766407980f224640df853900f2103c28a84cb077e1212265c05f09962abc1c18090890b017c24285e48a2b0f741eb8b62890b1ec41c18552881f06fc02f8515081e05e46ef8d8309ce33ea0dfc561081e14542a5853900f215b42428acf077e06fa242c40f00f2145429c85610ada152c2b783bf13be1214292456f80f2145429c840f0a9615842b68b5d0e0a287a2b6c54b036e05e42b2456b863e17922b2c53b076e2cd225ec38d071229720dfc1b7144a045c5b141b787ba0f6c512417987d607b41e5808f066e12f475c81bf053a01640db835b02f200841ac829b06a5158678085148aa721a418e8aae8a770efc1de8aa08a2b01e44d38079174a01e429c8355143e06f427385150a490d561e083db0a4a1ec41aa82b483030fac14a832b07a2137422381808a7301e45be452f8c722ca228ac6ad0d6e188c3408be51df60e0c5af450f863e0e42242c6ab0d6e36d434084851dde277c7088aae875723643ff8f3911450996195872500b6) (q (ReplayFast.packedGroup 6 0xb5478081110a6626ca099c0831e0209d409989b315060e1c0fb8be301ae2cf20fbc3c103d2175c4f8852f13fe13b4762855d1466054c517863f096a1bb4311864d03ee11c423a825484eb0b9478083dd13660f041f9867718de2c3a099c3d1022207ac099424787ba350a041c3dd06e2142413a8083186a122c1f98be30df2279c4e985890032091c29f89fe891730d428486770cf236cc24584951d422edc5b485d31e2d125634f862313ce274c4a28589017a033c15881f718d627fa245c69f0c461be44f389d3128a162405e80cf03ee0b6c4ff40838a12377c794846d02ca020c0558153092a171c287848b03521dea245c9e713a618c44ff427586e20b54088848b04ea26ca29fc3cd066e15345e882b917b514ce0f58394891714241b883dd1bbe11b405584950b8e122a284c325063e2922245c5090236122c1f945098cf21a7c5418ad50a122cf2287cab70a1e19f408d450f956e29ac59285098b12033a24acf2902ca06bc0414371892a377c23680ab161e089c1b8848b877a2aa2237c2ef098d10de33b86791952188c284439587820f742eb8efb0cf23a1c29942e787ba2fa433b850f07ed09d604c83c107ba29243c3832507ee14cc33c83870702188c5548437156d04ce17283dd02660f041fb82270cee19e43c98db50c4631d41068cdb091636b2099c2e507ba175c4ac89790b3a089c79285a3072a0ef437686f10702261432d85f51326389417384ed137209d44de85b9026612d4237864c8a6b139c519453387820f7477d8cf709c21d6c33b80b9029236d400b820c85af279c16b8944892b125461a8226892b2a5c24a89788a5f274c1c08a0884cb0cdc31d41758ef60fbc07f81a5035209920b3c16702ea0082287c325150514266d683ad02a63aca266cc8916910b96192831314ad08861728eee843f087c110866c892b125404c8afe899708f401044bd90060c7446e447d88fa197a249c3130612235a23ec67d089d11e644a8387113510be44e838111290be617c842e840b0214102436f8ba60dba0a5c30506f60cd40a540d381a633aa23bc32b1ba9117e1bd889c826b2454455813510090be63a682f8812b0a541f58094888702cc44a42f98af218d417c4423884602d4059889688471fcc05e87f885fb167447440bf894e215200fc01f174a02fc00f807917422d74135c3e30ba609ea05fc0bf0a360f4c13584230886035c17e4443803e02fc221845f08ee218425e809088ef0e24048888288bf0f7478085648887007c5be4423803e2df424285250d6e1a0424989ca84d7007c05f8079170200941ee826b14423c0414b856484d70f7400f8079046e2cdc77282b50b3a063475c8b06846f39541fe40bf8846007c11b81ef07da09ac1e683370ea202fc0448ec084d7007c29286ad0d6e188c340826b07fa2cd211bc4431d8a054c11b84850a4a1edc5074443846e1214507862f13f1108e00f8398817f31cc2c28359017e37ba210c51318f90f7e2538820873301e45d0431585360082135c52f132d08de4d68485127d01b60cc819514050186133826b01ee018411b805d074e032c042806d1e0d0366310862501b219ba127c49d063e396a11cc12d1bbd079e18f89d68303010c0f340bb87b2189a013c7391559007e05d8027030208e400f809107060e6455c4055888637fc6d4401f847206040888055049e007c1e581ed0a3611e413fc29b0a99007e05d8181093e14a435b8681003e009c13f838914c909fe05d80270302127c29486b70d0208e400f8391063a292a127c239017601e40c08111004a127c29486b70d0217e402a802704fe093c14bc51b07960bf2127c31515ce2a641c4831d072108e605d8181004e08e414b8090847302ec0c0849f0a521adc340801f00aa07b401382391b92108453242398176060403c8111004a127c29486b70d0217e4013823901ae093a11cc0bb004e08e41c48b3e847302ec0138181093e14a435b8681003e0f7c1c841b989b2189a0c0c055004e02ec03c81b9030208e45dc85250d561abc35b8db50c3a1a046568423089a117c426847710e1117e1f780ff0422085c0c684fd0dc2054c14b81d6889b27a423b8a0a8847149435b86811c32110c1c1842288872ae422e8af288471494357861d0f620efc55c81990c9d08e61a9823908461ec21a9c3bf077a2aaa0c0c3530886149435b86810301110e14a832b0a4a1adc340844307de15ba221c4930a7d0d4e780885b0a4a1adc340845f107506e602a8027017606e41a98393866e110a03fc0ff1d22099c3bd84fd0a0e06cc097807e86a701e405d802700aa06e45dc85250d561adc6da8681195a0d4c432884d080a20ea1a9c3530726110607f877b04d606cc67d439393d228041c4850e86a72c4418ac3d908ba189c555427f93d211744f9424f93e6117c4ea41b98a4a1adc3408f010303124c41d4055804e02ec02a849f0a521ab43118c171369015601380bb00f201540c081b9132a25ac1c183d7099906e61e085250d5a1adc3118681187614220c0c0790176009c02a85250d6e1a040c0896b03720e441c6895a83730c5c4ad4181804e02ec03c80550a4a1ab431184370a69015602a81810372149435586b71b6a198c3408cad04fe0c5440b894712f6265414a83ef01fe0cac1c183d703320bd4603824f07250c5629286ad0c46) (ReplayFast.packedGroup 6 0xf04123403596aa264c3ad8b74802b020c0e581090056028c06b890902a23c041e880fb01f2315c0918251007604b400a8ed1084a068c2c884fd05960ebc07e4015821200ac05180d702a2020c0e589091e0203ec62b812301f2094401d812d002a36046f2825b0ebe01c42aa8d931b16347c6858d8d006a365200ac183002a3192096c00b18c900ee041810901463c040e5802b01ae0f4401d827109fa08f409682bf036a00ac13884fd01463acc1d68339035906d676881cb121203ec07c8c57024609440a98183002a096c6c48d8519da11ec5c181b5135504b609680e706b904b60c583af05a204b4109423d805600ec08483d1019a08f45f082d08077042401582c106ba042416082b70106028c78081cb0056035c48480fb18ae048c1e88df70396111c0c1800b0076096c1344123824629ca07ec2cd147a033407e412392b20dcc54340fd81ce062a07dcaff12f22c54528837281f32d5452880f88147028c04181cb1212028c07e81230106353c1208a17128a28dc50489d301f60f04192823e84830b540418111171609044c98b61072a2dd2120c04104821c141e0832512b109061928a8c83c7078c67740fd82a2020c0e580a31212048c07e8a17128a28dc50480fb078208fe123853481fb05440e5890901fa010457f8b9706da29ca07ecb5515e2168c5ba40f993260dcc5b740a38056042407c832b014e372407e80a281f3042401581511d8a054c1e8833706b208fc63c8083024603e41208a1715fe267c5cb859d1e4a304437686f10c46196c620818d091a07ea120c38d151a25642618a5681f303e469e415185ca054207cc3d105820afc0c28d5119ca10946a5847b01f226aa0f1cd931b160e4423984c109f506d61b9875b177d054657f830f14e503ee50b8945145e194c1b940f99706136c07d402b810604240f18295065600ac5978123172e03e40538b5506fe0cd40a8851f07de165c17a85df036a2e4a0a8c99f142e337470840f9933e03a407f8a1719ba31c2015c1e30106048c07c8c8d04820e0c0158b49130a11641b98677168236cc27386648057020c091810903c603e41958295039605440f7851f01fe0fbc01582f5036a053c3bd4151877a090464682d70e0a0542120cc8d058903e6084832b052a0f4405383eb01fe03e407e80a3012a381402d802104820b2401e825904da274c3198a8c858b2c94162899285af0b144a241e397160b64041812307ba0b5c59e831307ba078c4d942d9972e020c0848b4916360f641898f0103c6270216bc979058a2b920a8c2c5138103ee1b98ba8810704246e9808280eb01a427f84fd0316084c1d680fb04fa01d40a841239e020422057c3c70cee19e46da862318e231d466d81fb00ae02dc057812281ef0cdc7a2826701ee0aae0b3835a8473161c014417996362dd41288a8c82132e2c56a82ab186a042411c817905ae323416c8e290cf2188c5f282e709ce2eca173cb6907060c7c5db824717750b6618f89c113260e0c123854b13790b5e0bc8a511c5219dc5878c6f177505e60bc8ba30a2e1b941558c35021226cc18f8b3d07120e4459e81591b9d08e608482d7178e08e216bc2d902120aac61a817905ae0b9c238c5170dc90b9e19b865307d60c7c5d88a2318aa301433b42d78ca638a433c89b3167a0564173410982120b5c51583ef08e23d04491447181fe11c4646831f18aa19dc6d98bbb176e3bb45b444719e8a248a16bc2ab05ad100e637867708b90b5e61a82d7161d082e6068c7e82130f6c18f840318aa19e431186771b6a11c416c82d503d60aac61a8111041a082c23a85d71d0e26cc49184e902122ecc5b4819b03f607f40b0c161002d11d623884ed126111c616c83db0106145c18f840318aa19dc6da820b031a11c475c8bb718a62da2238cbc10e721b945ba440388e2248c1ed831f18aa19e431184f3080511c615589b2886f2dd41138af085b30b64587412382ae048a201cb3d18262eca173c62303f50b661df82d7844e2eea155c3d3025605e45d142978b1e100a141c28f08ba19f463f417995aa11ac04183bf063e05e4646828305560a5c04c899307060fcc1238677137a31bc2a58978855732341df829701320b5c3828992852f32344e082ab16e90a0e0bc831f0b120efc235808305062eec16c854b16d20a5c5db42d99bbe02ac5b48b0f07060dc214bc383048d0a0e0bc8c8d08d6020c11cce290cee36d41738a2a83eb13f410c4179886e0c7c2c4846b0106072c1e9817907da018414b844119f63ca46ef81b3088e084415e82391a8905e60fa865307a60c7c2c48e290cf21a7c141833702f20d641158c7f051e2c3a141c6531c5219e432e869f0b1211ac0418a83031e2cf20fac65307a607b418f8589077e11ac0418e290cee19e46da869f03ea0cdc2fb835907d608ac63f828f163627c46978b1683eb194c71486790cba1a7c33b8db503ea11ac0418a2b05b20a0c5a24437813226ca1b8c3bf08f90b9e7088b68850726f456e8589031e2a2a126c3d30a363c6c126427587660cec387420187da0bca041c083174507de068827d050606a4054413382de0802041c08317150026335800881072eec491808302660cac0ba81f704ea274c297838709ba27fa13acf0113660f04195829507ba0b9c2e3843707ee0c945358c5309da2a2a0fbc1751456))) (q (ReplayFast.packedGroup 6 0x37d46da86230d020c946d5873919b60fd402b819d071e027c05c800881fb02bc57140bf893a02fa057c1e7000e03f408780ae8253066c33b40c381863d9a087c4f30762374c088810f15f20f6c2768129025a058476281530f4236b431086231b661ab479185b10a4d058629285d707820f6c0f586ab0d5a10746da86231d0e2bb45778dab041a36b466d819d02c104a61ed81eb0e6e25d44bb897b12e204a425a85250bae3b1451c82b50552381c74e86ad02a6015c0ce85cd0ba21664050869708dd04b6584849d1da60c9452c410f9ba627ac49b89ed078212744f98dd7064a2712057c1e709e6001c0f3810f13de02bc07e412992f6314c4b640af8222072c57c812909da02ba094c20b07b61494094812c815f0f6c58c897716262a543c88eef0cee066c057412d8a4a0ad435b819f02f1043e23681e681fb04b4003823f021e07e41ed8241101a03f43e3424183f204544b941f99ba6214c4b78af70a4a02cc35586ad1b6a188c12082db03f1043e4f5881b126e374c1e0810f13d908fe09681a103cd04b6003823f04ba0c0c09684a7056e2a44769895c825b04b442942b78a4e1adc3408eef10a63ce44b7425d800e08fc0f3817104ba3b1454c8a8f18a609a6276802484bb0c0c0b88f2f044a122411580ab0b0e0ac4725865684b70f6c388423f93d60c1c4eb823f0f1e27ca120c4e30e72017c4b68859022a2ba20cdcdb5084e36ac1068cf70eb6066c120420b9caa082a0bcc68102f104b61ed83030f8e04b42ab820a83cf079c5714241805a005a0f3c8e9000e090400f8dd303ce0f3428b825b04e1079e4f5893709b2079c3e34241803e001c1e585191ba609c4120825b9ba638ec29286b70d0205e4128c33707f509064f589d709b2079c38e423f894e206a0bcc17915d108f60cf862a84730efc18f8e5084270c7c4ae420b9dde25720bcceef151d001e0bc800715f1080e79e8aa283ef129c10141b589462dda0d9caad1a722d420d6cf3d15a1069e46b83e70926069a0bcc00702cb0da45c640d7882e23fa03ac1bd1711016e2e98035893a3822003c05b15c600d40bc805b01ae01d459a8b3f12fe0f640038aa3060a069a003c0070bb60e7c0b2850103ed05e602d80d702f1069e2ce85891e3d035e06b805b006a3cac4bf4179803e23da06bc05b00eb130c59f405b80b600d406b816d02f201d44b983651c322c3429287c70d5636cc1928a4d082e29620bcc01f11d105b6276807881af016c06b83651c32374c29286b70d0212b206bc03500b6035c027897281af016c06b852502f21ab206bc16d01ae060e19b842082f3188c6d6854711d105b629286b70d0223a422c8aea82d712744d341358c12237a065c1b302d9016e01a805b01963c044da8dd307b20f0418983f70cfe19d42488ba481ef0f6400f891d115612741e083131c1d032e02d84c31e02374c31f86f30cea12444d3405b80b611b406589b501960f0407b8135159e127412940f7879a0f640148ad70b0e0c14147845d0f4219e40a9869f0415032e1e680f708da130c4b284ed077e032a02dc05b15ae04d672a845c80b7130c02d801f026a12246ef8587015605ac1df865082d723640a8c49d04a904d64518897093a114a02dcf2b00b6089a065c9b1131a00ec4a940759b8a3c8406580c100e904b63e385e5077e202a02dc3bf12c900ee1858381048d00d602d84e3007600d44278dd301ae2154219885110b612740914035806a016c01d88630342374c09683c1102610d440b412d84a6089c225403b80b6138c01a803b15c6068406b84a71c3203e44b6812312f500ee01d83d901f2068409a405b806a0c0c096885700b611b40a8880b08ba19dc6d9863f102d05461e683d907821e841fb81530cee19e41ae8db30c461a7c115863f19b62134272828f110a08e463f412d806a04b457184a7060611b44b983c11bae2a642158770825b00ec096846d026b00c44da412d87b21dc40188ad68247174c131410992d6105c4b040fd864a20aa07dc3d701f30f0434840a3911e105c43640839d4a30947904071862201561ec871c806b00d4474803500aa01c46e987ff093a3bcc4024071806a00c44924055806a015440284030ff1015602a803111f901561e680550b0e00a42448031026a247202ac3d9083e1c444714035806a215c01a805480b70f6418982f107ee19dc6d9863f10c901561ec8313003e374c1b4871d109900d600f8dd3006a2b8c19484a7003e145c0f783cd04e2161c29486ad0d6e1a7c340805b153201541df8c2280b70f742564035803e374c01a803b80622cfa01ac3d9094e007c28b82710b0e107c29486b70d0238a456b402b834e323a00ac1091ba604241e8802b014607bc00a82950656147c07f83ef10e610ec17a8bf7019a016c2bd8071080205ac27e8270802b020c084802b0146035c0a88f01002a12fc27380f9006a03f40e5890906863acc07d833302f200ec6488a8a81fb2d544c983c1086d03ee6c98d810a5a379412e825b0ebe01c43688d8d0ace36546c88cc91a3e386c26b84451ef503e6084802b002a31cc160835d006b042404181cb0056028c06b89091e02054c01a8aff12f21d6c58d40358212028c780802b01ae054404181cb1212054c01a81091e02020c5c58da90cee19e46d986230c7e36b44e0403b82f209445f88aff162e) (q (ReplayFast.packedGroup 6 0xfbc0f781050202040c186407780ee0c0400585750112007c3c28183012501de044834300aa01dc00580ff07de31cc6658bfd0b2a37b42b18be10a3d02261a18055001601dc04485110196106c0bf84d10a0a3a42044c00b09de01dc1a1805509ce03fc1f780e301120de43bd4089868601541f7800b00ee03fc27380e309de022428883cd18e611542c583fb01361d9c1d9833b099e016472980cd0c6a15e417f40cd869a0332071c511083605fc0078bf909a103361058a7a819703fc19b80cb179e073c01040778662002c639834300aa033425d817d00ee2ff46f685c302b501de0be8c73079a0fbc22a82ad00ee09d41ad40cd8112007c14184af0199022600585130686015437284e706ae0f3422a851318e60fbc19c82750206018c0e2841b02fe0b02023c01f00f205b40b088a70132237a005c00b06860154071832b01fe0224023807907de07bc1e6854d077206641088489029e0e820ccc089068601540f783cd0a9a011c00f800b01c61e1419583010127007c03c8093054e0582071c047003e0a0c25780e309c60d0c02a800b03de37241508047003e0c040cc8c5d09121d9c1618d2d123e089429284b502a61aac35686b71c7e36cc34b86810ab6035c2638391047618f436a85c50b823c5c46783811215066600f85270d561adc6d9868101ae0e4421783c1199a375c16840e3808e007c03c8283011200940058301079a1d4429286ab0d6e36cc34080d704921e3c1688c54819b007c07140898686015414a80890686015400582950661024e00f85270d561ab46d986230492024c15b400b86860154005804703320fbc0f78295079221cc07f86ff087603346e4807905ea15ec2cf8c0317ee053c13b41d187de0bd42bd81ef079a0ee40a782190b3e13f4665827083330d0c02a800b033203fc1e6875103a1066600580898686015407f83ef07520ecc1fd848918fa02240fa4105852a0742049c5270d6e1a043558db301ae0c5c16f878f1215002e023807909ee011c00f82830686015400580e90202040c25780931d4e1cd439e8e3d0f8a07dc1d5842319e632741428cf081270d0c02a800b02060414023834300aa002c257807907de06640498461023b37ac73940939da2258a005c34300aa0fbc08e800b185e024a005c00b02090476023801f00f20d0c02a83ef041e12bc08e82f51bce12bc00f828308c23b4413c88c8823b0a5414d8be101c23b4408e84610fee379c136420f808e007c141834300aa0fbc0f7800b095e06644b482fb04c204742cb8dc90ffe1fdc3fc85890636387a105ca6704d629f20e8c3ef159a08420e7c081041506661d983a918f1011e0f7834300aa011c6e4847081cf0414049404786860154023877b1d22013c120854b001e13f4073809b84e23c741ae40479ba60cc41a1805507de145c1388dd3079a0fec2c7827502060ce4031810512d20ecc08082bf0b160cec02c8deb01d2026c0c5851d008d04166df8c42808f009427b89690a2e09c42c5858f1ba60f341fd833b00b2159c2c3846b087210642928105008e394c0fb81cf033229a20e7cd0f1a3234346708ca71a26378435241058d5636cc1ae822b020a07dc12882a8820b14f408281cf03a1041668d8d191a2a329c08f8cfc813707bc107800f09d6137c04d84b1024a04141378d41072e1c0a168c3d712150aa635586ad0d6e36cc34f868101ae09242958c7f07361512124c8d5082e238a06bc0d7122901de0808103049201da128c32705520942166c261058a0ecc63c40e381c60eac2118ce6858b0c5413042c198b2134215fc2ad06310ade44a88c70c122302154c4170ff50a0e24e84a70ffd09764178417107507de44a87f703ee2302128c31b1099090607f83ef03de0cac14a83c90dfe0354439843a84170a6c23441e7894e22320e1c4bb02fa0afc1ae41bf838622e20d3c8ff18a62452087c8b30e7223fa02ac0fd00aa0da4492405580aa374c00f405582a203f40038055021e0f940df8493034e079c4558403112d079e3e381a786d22452087c3cd021e079c00f81a704a200a20f3c893117e130c45941a7847e0f643e3894704d624ea036c90d034e245202ac39301fa01541f2815100da079a0ffc90118a624720e1c90518a624aa036c0fd00aa06fc0a840558a3609c42c383cd02a203f4003810f0aea015419b8359045601b4141836913d101b61b48a1880ab001c07e810f00aa007c0e1832d03fe043c036823f04160e0c30f8da8847f280c1358a18838703f4003810f00aa001c26981c301fa043c0368d2309ee10e468f8d251a4217042a785c50da61b0c7b8838d070a280a036c19900da082e4ed8403141507e65098d391279079e29282b50d6e067c34088ff1dde235202ac8b300aa22b20b6c01f123505962f287c70a6d05460b280fd000e05b40f3815103f2082c4d4849d1de626fa105c31307ca1f1a0fccb81093a3bcc5ca415188da122400f8161125e161c0a8891a83cf28545108179093a0c4c1ec846d199a250a0bcc01f117505b60b280fd000e28a45c48dd306260da472883bf15bd059607e800702ca05e40b6419b8a4e12441ef417982f2374c18983691ca20efc56b41799ba628b42a4822682cb059407e4161803e2442096c4a31435043e189830913b902e6253882280130f041ed8491093a1aac35686b7199a) (ReplayFast.packedGroup 6 0x3baa07ac023170a2b0c59884831dd5039e4d8816b0a421aac35b8db30d02025c2b6899513420dec1eb811a81cb0cf413e403f936a103c378865b12e600fc4b240e39332001c1de8e19136a038c20786f50d020fcc1c3837b1299038e189821281a30abc06840df882e2e22068c023166229d45ab8ac3066a058c1e1822d06fa0d42062c9990d561adc6d98681012e0efc06283dd07e615b41ce40c592b626544c383d7003102862b08b88812f04244b34047882e21aa013c4a71091008e1a18023015e011c01380070a4a1adc340845d1421011e01383430046001c4f4834300460da40574027801611b401383430046054402380ae811f01a45a8404787ca0ad4292819f0d5a1adc311868108ba011c1b489a0808f38340a98572804f25941a1802302a202bc1f282b5033e009c23883691571009e1a1802302a2149435686230d5636d405783e5056a067c00581cb004e3b140a98dad06d2011a013c4d3155e1ddc0048026811313bc0924023801613cc011406b99820792034c3e1189d008e005846d004500e60e4803909ea025a011c08f0112023c00580230a4a1aac6d980a112d6258420b84ed12cd008e04780230016149435586ad0d6e36d43118681014201ac1e08dad00d2054c1808eb308ae0eb46548ab90e7213b456f406b8016028429286ab011e01ac5568db50e722afa047c08f018a008c00580a1085a0c7c0b240c5811e008c50840b7863e01ca047c239011d02861e680491d89026e1ed831f0f8d023e4cc8b87078e3cf429286ad0c46385470680b702a6055c76285250d5636d435681eb05aa023c2eb83e91d0e005a047c5250d5636d40058b570e7213b45ca408980462782013c027157d01ce1ee816480d713b40054069885a0fda00bcc75002e31c2031c2e30525017e048880e809b067c2704049866e0ae40148166808301ac3a9402983e609fa011c00b00521dec0d281a901fe00f41e686f907de0b341808e9109fa072c27a81df1cc60d7404d80110a1a008c1a6852516ee1adc3408391008201240268d031a0e153c5e9404d8b92355408f8d58809335bc6b18d5b05161aa2020ccb1194a172465c403d8ef606a40d28e910a0e1be407f83ef011a01a408382c480530fbc0058c2b00160f34014833705721d4414d82aa8053002c2768029058e12bc1988d410016353401284f30a4e1ab431186ab1b6613d466382f91ace355c6af8287087a09740208a3e80530f340148297001613b41f7835706620ecc19c82750202040c031811d02ce0d74286803d09ea12c4092821b0021011e22d8b848083369418e894e801701041a18055008e0cac26e804106860154023832b052a1eb4082800b009a03442ba804900be14943558db5021e031439c890280bf01e40bc891b02c2241c4978927119607ac2eb83250702078a026c079009a017c071808901be067c24e862a80bf013445a88bf1166016c458404d80f205e448d8161120e24bc45380f50921011e020834300aa011c6e4808f0a16140c19f80e4808f0414073828300160d0c02084e300be03ec2ba8f291bbe12240df815302d202ac03985870a4e12d471f804d0d561ab46da86930d2e043c2638559018a038c02387391bea11fc208819d0e46242c050846506be390c2e885cd05d1031645f80c5116103ee14180fb0a4e038c04486ab1b6a1ce406f40fb91661fd445880fb1125041600f80e79ba60102049c947104e36944f44047856a0fa41f0890a8083002c02080470726007c049801f00f2022407184910d561adc6d986811dde092446f40e3803e01e40ff816c812722d445988ad117e01de24e831f0f1d011e005834300aa010400f8093008e0f3416a8077066e2f441a1805505aa002c0208047003e024c03b8337079a0d6463c856318e631ec75c4077803e01e40ff808900ee037e39180091139024e45a88b31126026445640418a2e1b940208093121e249446d8903077e10742924093801622da03bc077125e0884471407787b6314c01288df0e5e229c08880768113069c488407782523bba020c5170dca0104751815300ee022404985250d6e1a047778ab08127064c1c182ba811338ec5a740778016284400589e10016395403b40418a2e1b94044809301be0d54020899112c232b46db8eee80830f6c08b8041077e0c944a440df9c762d4c2428b56819b26ec629898e8127022428b86e509ce024a065c62d0c4638344cc40938a4a1aac35686b71b6a188c3408e1101263bbc14c409383662622044c5170dca002c04480cb0a4a1aac35b8db30d02024a065c23f1429024e226807713ca105c4ed40898a2e1b9400585250d6e1a0404489db13ba116449a40898d6e1a04356862300ee139c0fc4077885a38a2022c07902da04d4453400b868601541f7800b00ee07bc6e4809300f2007c044832b0506032c08182eb095e039c02284bb0eea01ca022c04504e6339c46384430fed032e1a18055001601dc0498089038601dc1a180550016024c044832b09c6007c141807903de37241f782110a4e12bc0078c4b0f1a1aac06f8dc71b66044c0a7827304b9022603c808901fe1bfc0f78dc9052a0742044c1ef1b92022406540459c7a05fc0078045031614145ce408982060404044817b0e7902261e482951af23dbc04440cb83de372408240939ba601da044c3c9052a)))) (q (q (ReplayFast.packedGroup 6 0x1404980b910460c741df8dd71459024e795806e80eb10fc4f7407387d20f94580406f812601d4039806f01d2008c595809b036a2aec5c68c710196058c2788b868137024c039806f01d2008c6f4852707d21ab431184f307f1024e03980e080eb2664039c06f00e603a451c407380ea01ca044ca010c7e03f203ac00513c2001401189fb00ea19e433f86230cea304c29380c9144d01d6202854280e701bc04480e907b608346da86770046259405e897e80df01cc037899915763cf443b406f800a01cc0738075022a212404d811500de223203ac1e9000a008c05c89fb0a4e1ab435b86230d02024c6d68cdb00ea0312073c94112ca096c40a409b800a039c04d81150046212408a83db1c5219e44438ca110c5026e01180b9013627ea073c8150112096c4b240e389322b1200bc5d707d2087c00b40e1800a284206dcb05044e2e9206cc3c101a327bc1138a2c80e713cc03940c989e204b2062c00513c1030e1c38d7c809b0dec02640bd880a254a05bc973044e26d2044c005128101ce011808900e602dc29286ad0c4602f455e8c13153902f63048e0d16fe058c59440b7933201ce039808907b602dc06285250d5a188c1de81fb02aa057c0fe8c130d6e1a043558db503d6044406480bd15b61dfc1298016817b188c1de81fd03f6182403a8baa816f149435b8681000a008c0688e290f8e0c9451d4073800a036405b8073013714a435686b70d0202f2044c09b0a4a1ab431180c30112036a061c9990137038407183db08d603143e38a390a4a0ad435680570c4636b466d8c1302be055404f809b0efe030a071c0e1000a25044f085250d5a1adc3118681182610144e740e181c20f6c2358005004603443e38a390a4a0ad435680570c4636b466d8149005a027c04d877301850386002802313f5036e0118b2a8193125c03983db018a1f1c29283010d5a188c06440c587b60ef429287b10d6e0e1c34080c480e7001406d83dd1c0e16c403940db894613d450e40b7926a02dc4a340d98046276405b8a0081a3008c4af82391271032676383b4818b0f6c7148948817b188c0f48c13076a33444f18075146102266098b86804306bc1f5802b0041020619a837b190501d61e185d707ba1e3c3678da080e3129c1e080da80df0f7418f80891999011e2538862807f14e433b400589e6001201dcb6b09522d6200ec3bd00e90016002800700762ed45688b8716160f0c1134005800a0074011803d819201ba01dc047003a001401e81191e8600947a28f2902a600fc01d8081093e0d045828071158d02061b084b50a421aac3568db30d2e105c2ee84c716ba103427a8414808f0074002803d02323d0c0128f450076011c3798675058e148201fc01d000a020401ec01d0076001413484b5007a21dc7948153004609346ef80c9000e0c0c19684a70a421ab434b84c90912123c696834b1b1d00f6064800707ba0ef418185e480772e3401d8005003a02040038ddf023202ac7a28e19007a00fa040c02300df0fbc0f78f291e96377c03283d301c20a6c01983b88077001401d801c807f213442d808510e100ee01d8b8c807b008c1a98dff0bc900ee011835301920c0c1148b10800b00ec00e803d000a2e2201ec03b003a02045a7806f171a105c37986750936148201dc01d000a00fc569803d15260204558803d000e0ef456b803b148500fe00e803f017a00f40408007000a377c055808516cd02f601e8005161900fe01f803d000e0ef4040806f1bbe02ac042853116b902161478305077a0dec22786790d3e30a4244403f810200f401f80068103370413383ed09fa0bcc1d3833d040900fe1de831f162201d4575403d9d221dec07f84fd0a0e06a40d28085025e04cc010401d807a00fc0d6803f003a221a01fc01d007a025c01188630046080a01ec99912ca008c00e897f0a4a1adc3408405007a0f742a28808807b10144ad401d810200fc01e801d017a2e1c0f48b0b1e8a03a456885d708ba19dc33c8659043902f600e8bb4810300fc01e801d01022e1c00380bd06f62d9205ecf4107aa12da040c007170e07a40408bbd16da2b640a58b1281032ed45b28051882e36bc063403f803a26ba01ec01d00463a8401e877b01fe1be40c681a9034a00fc0118051167202f45b68ba715b22e3c1b18080817b2e1c06285250d561ab46d98623082e336c55980bd16bd031656d8b7117560f5c040c37b090d01460408141027e125c18085270d561adc6d98681018a0f046eb8051168503165c880df16a10146063805116e100fe4c089bb131e26dc19a8c8306fa255200ec01d007e001c04bcf3b182500fe00e803f136206f4071403f803a008c29286ab0d5a1adc6d986230d02025c7a280e9007d025e26980970ada0fe422e897a803b03143bd81a503523a8437c80ff007a034400e80e70a4a036435683dd07ae049a073c51501b30f0429285e50d5a0c043118cf5027d03460118081028204fc24b83010a4e03443568ccd0c460f741eb8c13164d03163bd81a503523a8437c80ff007a008c06280e712fd03160118081028204fc24b8301018a149a03ac37b048d007606c8b8d01f601d401180f516fa2aec1b085d7169e007457c40fb9d422e2207ac0071d422cb206cc0f500462cac0b185d7096a07a407d8b7d1576036477540fb8a421ab45be8abb0c46) (q (ReplayFast.packedGroup 6 0x98c35586ad0d6216ac2cc859b0b5e36d46d580570179003e001801f116e00b401b8003001601e400f80ff1d2213f428380130bb61dec1f781ed07a63ca400d85530066003c0204037805a020402e402d8006007c45b80030016007c016803711e2226c47a849d0132234c3c585971af623f201bc0ff0006007c01b890d0196227c24882230d56235c0538db301ad00de001803700c2007c48c8003003e124435686b70c461a0430488e307ba00644604061803e228c44b831f093a1e3c45540378f160cac1f780ff052a0bd42bd81ef000601e41e88037043237b427e85d8805b007c0018061005901a61de825280c3007c001806900c2021e486843511c9021603c801f11d610d41cc406180060ef40304069803e01a44774061803e030412988ef05fa35ea01dc0511139003e19580610ef6003c060818d048a23dc180803b010a08b4696813b1bbd021646588cf118a0074461406d800622da02ec003003e00b4001805500f2007c67d8ddf1e523c0405580c100da021c042805d11d624bc22988de80bb007c06081dd00b9021e1e983ed088e0af4244405d803e0172042c8e7121a240404288d880bb3bdc37986570492035c79688e88083017414e80410d9a16540c240819bbe02ac1e980031bb601b40308055003e06142c3808111de238c191837080db007c03688e48103030412a88e880d3007c07b89148077238c46f88d70102235201bc295014e034a016c055000e22ba001c021005a0a5419587ad00062e3401b80030936149c3558db3004200b45f48b4f09da037a016c06309ea000c01b80b7004212cc29386ab0d5a36d434b84f316fa2ddc5c3840d1d9e2cac1e48093096a1ce426381d3169d000e010800306560a543d684f5000600dc0108295065602dc1e884ab080e37d429380e90d5a029c3118cdb1b5a02ac0a984770592050c045808d04c2021c7824003806e13cc01d8003092e008406a80b7078228e4074814506023942001c46b07b602dc1e081e9015e37d476985270d561ab46da86231b56336c6d6809f005a3d9c30180031d0e175c1298794807702dc1e0803b016e149c35686230d6e1a0464b8dad0d563b4c034813d01f901a61e081e902c60e1c1a28a8901c2295201dc49d01b500de031803b142200dc01d84f509da01a424d80a10a4101a627984ab09363d140d582670262079421885e3072e2dda01bc021006e05d45088021006e0a543d6803b806e02dc1e0802102ea287c516849d1bae0c944e640378042374c05b802100760d0c01b80d9142100ee05b8021007601a41e280d1142101a607380fc807713d4203803b1be236cc0348af88077008401b80b701ca386476784b706f613cc01d8aec81431aac6d980a11719039605b8f450356149435686231b5a054c0f2808d01ca0802073c03713ee130c50040e3893a098a070c3e70bae0702067c3bd06163c5205bc0211e02266406780e1077a02dc071802080af175c02b81eb09aa06742e6864d08ce03cc30585e905da0b843258413046a0d1c2af40e386560a543d6816b1bea149c07486b7014e1a04063898c81c3033c07083bd03aa25ca070c02102ea2502067c0e1019e03f421a89b4819f033c070849d09221adc34080211bea03a4053895306ea2632070c0211ba6269a067c021006e2502065c07902c101fe1f58e92803701fc22040138026006a062c283124503063c2892280e70f6c039409583e20252057c2a10041026e0e5810480ab0d0c02a409386860542037c343015d007e0e5801e8037006c09740698c7e2e32031cdd3004100de0ba8006805f36d40f583e918e2018c3364021804200dc55d40218126162401b806f0042024c148802310ee127c29386ad0d3e2cac0678a6e8043024c276800500de00dc0628f291bbe04840a981731e9601bc06080ab006e00bc27a8020805f2e3c5c8808f07d210d42488afb005e1aaa010c09b16f22dec034849d1de62d2c0108af4818b3ca46ef80ab02a605cc509809b09ea2832049c03701262df201bc0e109221adc34080e7077a038c062803701ea032c42640ef88160daa073c023006e2a8a071c4f501c200dc071806f006e031407080e7077a377c79481210116024c6fa8e5b01d20c040a340e79bbe3ca4055815302e6008c552809b09ea2a7a070c023018a0f6c01b80930a762a843d883871481031601b80c4813712642068e850d261a5c27c403789da00da03bc387066235f201bc03702e601ba01bc239006d00be12b802e806f008c0378093000a026c03b8a310922127401b409b877e06dc2b540378d5a1a7c7948ddf0156054c0e58037144227f42c480cf13a100de18f86b70d021ac42fa86ad0d2e1a7c3558db3077e12d426484c70912161c15985bf05620e6c01b811b06960a0420b8a0081270384756809304d20384073809b0d5636d439c8b8d0d5636d4638809b012600145a7840b01dd039e002809b1421038604d809310ed026e0708ead01c2026c00286ab0d6e1a04073809b004603ec0638aab0652109c1c840fb9b6a195404d8093004603d41de83531536102c07e40f587b6372a073c02313b227a4029c3bd00a5038604d8093000a206442680cb004e149a065c3db00460bc435586b7083a36d46d98681108208342ee83f705ba102c41e40c98b9e08c204dc239013502f61ee87b08137) (ReplayFast.packedGroup 6 0xb431186ad00a900b600683f8804f009c29286ab0d5a1adc6d986230d0200b41de83dd017a381c1c3859707ba0ef41fb8045082e003401583290146025c407402b87ba0ef41fb8301003e001400080530fed000603f825907d6008401583d1052a00047028401059e06041654045803e003404f84e3008900b600685250d5a188c039806d012e2662013c00d003e01d404485250d5a188c25784f5004e00b43b78ba4805b007c0068075013e26ec4d684b500c1009e00689a5012e2e7a009c387001a256c04b8a88801b003402e808700b20f740138ead0d6e1a042a2800d0026026c0168aa28117374c00f4087804e01640068013013602441c68a6480b3003404d80131655009e009800d0136218a009c00d003e3cac0098059001a0ff433f86750a520e241de82f7003e374c1fe86790cba1a7c2d48027031e389a02cc013001a0e2400f8dd303ce14a435b868107220ca418f884c805b02340064013802600b4043811100b20262043c02d0026044404384e3001a2e3455d81dd07861494357861d0d6217d4356869f094e0c842dd80ad0b7e15a45c38599169e1eec1f1837f066a06ec13d815d032e06440644087805a01665c6800d00631ee45a7402d805a004c006801f000a0f4c22a84a70a521abc30e81850b1612e402c825914de3c2c0ec402d801a072c00283eb01363d2c0c38f288027003400f8f2b10ed00360068013006200b4005805311ed00fe06b803f121900c6006890e805b2494006c013001a00b4045808700620f7425380050042012c04f82630ba606844fa408b810e0014010804b03da37244fd408780a600c2034ca0f1b3600fe7058eaa80630014010804b142100b600680050042012c516400d8126004c04f802d1c421a5c3498c530bae07ac006803f094e014c7218d7b1bea149c2e885cd0b3203b407586ab1b6a31d40ce84d50cde00840d08b1f0f2e00c42798b22807f00340168111000a008414a83eb079e07b47028ceb058e35ec6fa859701d2037412c81b0801b027c0168e210d2e1a4c62983e90bae07ac00684a71c86149c6f486b30ba217343d38b4d0d5603b407585991b6a31d40ce84d50cde027c01884f3011d00c61778137010d00360028021005a0fa42538de901d20a541f5809f0a4e1aac645825703d6175c1318db518ea135433784630a360254103800d015100b65c683db08da1e6c59f401b970a2d5c24f823c8027006c400802100260684431401390ee0084002804b104600840028dd3013e012c0098051077a0b1c2938dd70d560c0469a886a802721f4413844b077a396c003c325107500160028013000e022c03483fd0cf2188c31c803f000a007c0188013000e022c050812b077600b457c40a1811600140188013000e215c25385290d6e1a041fe8af8813f008400184e280d300c457c40058026015c0458007000a014c03440058116027c009805700620014429409f8062027c04988e8813f022c009805700620b1c257810d0026001c6b4844900a62be2045c0311621001604580130062374c00288d11132097c472408b822200c40098007017e149c356862300a6022a019c681006500c61b4803080db2dfc09c899a80c706ac1bb40318062004c0038b8d1caa02ea02ac1e70a5101260078054806300c400980070092018c455891507b2374c4718771006e2012024c013000e0d0c03683d90f36003c0244089911e025c40b406d806201b203ac00f1156247409c880480db003c009800700ab21f400789a110862e141f883b4806300c404989248063004c0038b8d07b2003c1a1879b0091004e0098031000601544fd806d0112004c50883bd071201d417b406d806201b4009c09f014e004c1f480fd01422be2009c09f002600c2053cb11013f027c04440a1877a0eda04fc59d1dc90226018800300aa2e340448b3f1caa06e2044c003124901be49f893b093e048a018c0a1013e01bc04f80a10112029c2538dd30062275c14489ea814f28040558a188113028404f819b0d561adc6d98681011201be03780311459022604480ab014e18fc4f540ab89b21e6a053c9f314320ef41a440a1813e206c413863f0de619d405c8528813f028403483e9013e03f43cd8af881432c4404fc83100d3215c1b4888c80932194225806880530f240148049066e3a6c15c84ca8133139c01240938c220082046c611003d022e4b783c51931021e0ee8480810b00844564081913e1dbc48640798042235c79e889e80e70d9c43c40618932103429186ad0d2e131c262834f1a5a3b446ab405d9e56007a02bc003006e001c47b800f0482008a020c0d50b260f4423b4037801e3cac0018037122a003c00185250d6e1a046e988e3080a233a01bc003121e0f741de85d7000600dc45281e90a4a08543e38e070d5a19d418085970c46147c668828d068a0e8a01bc5250d5631bc474403387fa2662016c3890179006e795800e8027000c474400f801e000c00f8924801f000c00f890f0006007c48c80130006002c00f88f7001e000c03c801f077a006c248824f0d56107446f8be9120d006e001800f077a0fa400f80c100360c04707401b803e030462985270d5634d448140138006007c492800f00e6000c005801f010e004c47383ff11e9004e21a8003010a003c00f811101fa1c841de849d0922093c6f48e0f0d66))) (q (q (ReplayFast.packedGroup 6 0x1260008b2e808f0004454404580022ada021c00113cd01060008ac0807f0004466403d8002298a01dc00113a500e60008a72806f00044cf403580022702019c00114fd00be0008922805b00045cb402b80022ec2014c00115c1009e0008c66804700044d9402180022a0a00ac0010029007e0008bc8803b0004560824310f5006e0008b9a801709a400c800b0036371427e801d07de020c10b401d803600647908ea51b0631dc13281710071006e0008019014a000400c800b0096099443d882510de067c448863b10720ccc1c08c828033000459e8003000a002c00d8019007a0934000801f003a000400f83bd009a1ecc55b831d0f6a36e433b867901da03ac6da8db30d3e31d42148f23033a17442e68599046213d4000802116c22d6c2528d2d1bbe123c2444021816a162415840198002006c00180050016012c00f8019003b2824194801c8033000c00d8018803f0004412836f10dd006e0028003077a002c032801b049a007c010800113ce0cc406189d280430f74077401f8002212c03b88388037000400580650a36001400181a31ba612bc0038a2b052a07b41f58ceb06660a8416a801b000207ac1ee83bd0bae0ca46dc8e4707ee03ac69687df150619dc1c3822f0cda138417b8581033a00ba00dc24b008605bc112401980020ef40268b68801700040058013014a001a00bc0010149004e0008b3c801f00045d9400d80022da2005c001161e001c001831100160cb40008c931861002e000831107b21844649810d095e00142ee86f50d02033c000832f14fe12846cf4009800228aa003c001111500160008bba80072e2c000c00d000e00240388009001a001c1ee80010016000c04f8005082e174c37a82630d023bec1c08e26800b00040058003000a0d94435400d8012001c000800b013e003c00984170de61bd433a86811d5605340008023001a374c4a840138002002c00283650031003e00480070002008c0058003000a0d9404f800d101e374c2e980351025002600480070002002c0028365013e129c1044009800e0004011800b000600141b2809f10ce374c1f185d301c621d2003cb8d00120f5c02283c10d220004011800b1ba62e3400483d7008a0f04001844b000e383a004cb8d008a0004011800b000600141b288711ba6129c1198b62800b001400080230012374c00f8013001e0f7407c80010016000c00f800f0026027c40e805b1041003e000800b013e000c034881e801300040118dd30026007c002800f0002002c04f83e91c42314c0f485d70006026c1a183c100e23a1c0048868801f0004005809f0026388431183e918a6000c00f8017169a318c25381530d6637a42cb80e90041001600980010016027c0018023000a003400d893d100e003c6e983dd00dd006e00080231ba6001400680010046002c009809f18a6006c1f48003003e262c407873b1d5612747218e210d5635ec6fa85d10b9a1a5c6da85970b3203a407680eb18ea067426a802102a605dc23780cc80430004011800b17ea000c0028eb300d60374033829e803f00040058023001e001200dc00f1311004e00080231ba6004c000800b0006006c512882714320e940cd401b80260004005809f0006008c002800f003e006c43e401f8002002c04f800301360d0c08a871700122212009c0010016027c011800d000a251c00789950e7236d43558dd3092226b2007c0950051000601380050002003c020801f0026149435b86810aa22caa00fc013154500060158013000200840168f3d003e374c0388a9c803f007c03888f0805b004c431402190ca23f4253801f1e72374c5554001804e00ac29286ab1b66027c20b8021002600b40238dd3000a00cc1ee8d7b00021f1a019c013165500b658e807110b900ae006801312fd009e0098b3e802f219c629881e8027001416a8013022200ac01381e9078a149435586ad0c460ed4668815f02aa005c31c86b70d02003c0208003006e22cc2a88084802f36d400b4027804e00ac006852500661ada013c0130006009a015c013008a003c002804100061f2c29288e300ae1adc45f86811dde2452013c00d11490066006898c802700640248013001a13cc01385250d561ab435b8db30c461a0431c802b1e7a04e40168079018e2352016c4e3082e374c480402b8ffa031c3fd40278092004c00c84f3005a00ac01380990f7200ea013c00d1312009c02f403b801a22740288078805b00343f98237102100ae271802b1ba6003400f803b007d00ae006808b0fe5006602a8049001a006401585250d5a188c31c802d00e201e2016c5250d5a188c66883b50c721adc3408675078a07a42eb87f90ffa0f7410a8c55068a0a8c1d1402b8092015402c8019001a00b41ee8ead0d6e1a041fe8545112d006602a8049001a374c00f80530a4a1ab4311801900e2020200cc01f018a149435b86810ffa0f746bd80190b2e00aa029c00d003e014c44f4059801a014c408405589e6004a000c59706020002024c045009201543e588051e7a238a02ac00d0f96374c03a4049808a008429286ad0c4600346e98049111a1dbc04883871501011600689b4804f0e2422f40138026009c02283dd1ba6008402a87cb012e12f43e340558042014e1de800d017a0e2423c4045805a025c5c3402d801a2662009c00d011200b40098090805b) (ReplayFast.packedGroup 5 0xbc00c8023182613cc0074015800200bc00883db06520ef41fb86790c460444005802318260132008c04b0025000608880110002009400a86c900d1005600b8049022200040088025002a3ca4011802d07d238ca000c003002a006c0038f29002e000200dc017003a3a3433d861d0cf2188c00a8f29004600a401984ef003500760e580350712001c02c4015802a005c01c4015803a187433d8014803b054c0ed8111002200940a981cb003a01ec01d81d68037006c0ed401d8062005c0e580690046044400880250002001c03080211ba60074643802700ae007c021402780d2008c3648195008202c467040218022005c0e581110002001c03080690046009401e80210d92065402980b319c1008602b807100b5005674680028023005c088803909d60172000c1cb00460004034400780220054003807f006200fc0178021005201aa008c4f30062004400a807f013a011c03f803f19fd00461f681ab042206f400a800700fe01b40d58027002a0094003802b0356018c07882eb1a7e343c26b8010804f001c01588ed00e60434671818903ca13d401384b106ee0b4c6cf4033944e304c02c40318066013c00a8007005600cc308803100723052019c03300da01d2019c04b00ea00ac0888ddf005e00e469e803300f632bc0e383cf00ce0152019c02f007201d40888c1d006500c6003806d005d00a6011815900d1000601a811100ca139c0128031065201bc0228391016219e401486231ba600043dc805e80cb0054003802f001e000c03b8023065201e202ec0070962009c6a6403580ba01941bf804880570c9c1948a6e800301bc01a802b00021df2038c07103c101e65648be4803b044400e401986860062036c1110015019e00a8c5a80c31024727405d80ce1142027c04f00fd015600a832e803701f400d404b802a01fa01fc039007e0152018c04900ba00c4016403d9956335a01cc039071a0e2c024403980720e2401e404780da011c025816300c100de01b81cd009100de1de83c5006d007e0588764803b007c00e4075802a001a036c075002501ae03d807880d3005c009406787060e24034405f80d6305c033403f80960e1c01f404d89ce003a022c3c1054900a6026802900da017c3dc804480ff005c003407999fe32bc085876080ef0034017837f002500ee01f81950075000600084cc80eb000464d40738002324a038c0010ca501be0008c8c80db0004470406b8002264a034c0011649019e0008b6080cb00045aa4061800224a202fc00115b901760008b9280b700045114059800227fa02bc001142d0156000891280a700045c1404d80022aa2025c00111f5)) (q (ReplayFast.packedGroup 1 0x2c0028329009600dc0118009000e01bc1fb86790c460444009800d18260144026802480130024088832900020f6c00883bd07ee19e43118015004a) (ReplayFast.packedGroup 0 0xea000c000802f0222))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23720 : (runProg 6 (evenMask 217) (s23720,get4 s23720 0) p23720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h39 h46 h47 h56 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have good : Claims4 f s23720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4743 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z719 u80 80),(R Z5246 u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6122,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3359⟩,⟨⟨Z163,(R (R Z4860 u39 39) u103 103),Z163,Z163⟩,⟨Z1004,(R (R Z5389 u84 84) u127 127),Z1004,Z1004⟩,⟨(R Z1950 u46 46),(R Z6558 u122 122),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3619⟩,⟨⟨Z340,Z4993,Z340,Z340⟩,⟨Z1201,(R (R Z5541 u96 96) u127 127),Z1201,Z1201⟩,⟨(R u109 Z2315 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3990⟩,⟨⟨Z506,Z5120,Z506,Z506⟩,⟨Z1418,(R Z5719 u96 96),Z1418,Z1418⟩,⟨(R u49 Z2694 49),(R Z7567 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4343⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4775,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5279,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z6262,Z1761,Z1761⟩,Z3451⟩,⟨⟨(R u1 Z207 1),Z4911,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1095,Z5434,Z1095,Z1095⟩,⟨(R u56 Z2046 56),Z6736,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3733⟩,⟨⟨Z366,(R (R Z5030 u39 39) u103 103),Z366,Z366⟩,⟨(R u56 Z1217 56),(R (R Z5590 u39 39) u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R Z7337 u116 116),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,Z4065⟩,⟨⟨Z536,(R (R Z5147 u96 96) u127 127),Z536,Z536⟩,⟨(R u29 Z1477 29),(R (R Z5790 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7706 u92 92) u116 116),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4801,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R Z5318 u84 84),Z928,Z928⟩,⟨Z1824,(R (R (R Z6326 u16 16) u80 80) u116 116),Z1824,Z1824⟩,Z3496⟩,⟨⟨Z275,(R Z4937 u84 84),Z275,Z275⟩,⟨Z1134,(R (R Z5459 u96 96) u112 112),Z1134,Z1134⟩,⟨Z2144,(R Z6800 u116 116),Z2144,Z2144⟩,Z3793⟩,⟨⟨(R Z401 u80 80),(R (R Z5065 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1304,(R Z5633 u112 112),Z1304,Z1304⟩,⟨(R u113 Z2511 113),(R (R Z7426 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z4160 u39 39) u103 103)⟩,⟨⟨Z560,(R (R Z5186 u112 112) u127 127),Z560,Z560⟩,⟨(R u29 Z1503 29),(R (R Z5856 u112 112) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2895 49),(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4829,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z986 u84 84),(R Z5346 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1867 u116 116),(R Z6426 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3570⟩,⟨⟨Z296,(R Z4961 u112 112),Z296,Z296⟩,⟨Z1165,(R (R Z5502 u112 112) u127 127),Z1165,Z1165⟩,⟨(R u108 Z2220 108),(R (R Z6917 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3861⟩,⟨⟨Z477,Z5090,Z477,Z477⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z5675 u112 112),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u113 Z2554 113),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4278 u84 84)⟩,⟨⟨(R u108 Z600 108),(R (R Z5214 u39 39) u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1565 29),Z6046,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z3317,(R (R (R Z4631 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4752 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z5253 u112 112),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6146 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3382⟩,⟨⟨Z167,(R (R Z4877 u39 39) u103 103),Z167,Z167⟩,⟨Z1008,(R (R Z5402 u84 84) u127 127),Z1008,Z1008⟩,⟨Z1961,(R Z6594 u123 123),Z1961,Z1961⟩,Z3641⟩,⟨⟨(R Z349 u103 103),(R Z4997 u112 112),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u56 Z1205 56),(R Z5558 u127 127),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2321 109),(R (R (R Z7200 u16 16) u80 80) u123 123),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z4000⟩,⟨⟨Z510,(R Z5127 u96 96),Z510,Z510⟩,⟨Z1425,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1425,Z1425⟩,⟨(R u56 Z2750 56),(R Z7583 u92 92),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4376⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4784 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5286 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z6298 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z3456⟩,⟨⟨Z244,(R Z4916 u112 112),Z244,Z244⟩,⟨Z1111,(R Z5438 u112 112),Z1111,Z1111⟩,⟨Z2069,(R (R Z6779 u16 16) u80 80),Z2069,Z2069⟩,Z3756⟩,⟨⟨(R Z379 u16 16),(R Z5037 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1221 56),(R Z5599 u96 96),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z7399 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z543,Z5159,Z543,Z543⟩,⟨(R u93 Z1486 93),(R Z5797 u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u56 Z2843 56),(R Z4472 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4805 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),(R (R Z5322 u84 84) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1834,(R (R (R Z6342 u16 16) u80 80) u123 123),Z1834,Z1834⟩,Z3506⟩,⟨⟨Z282,(R (R (R Z4944 u39 39) u84 84) u103 103),Z282,Z282⟩,⟨Z1142,Z5474,Z1142,Z1142⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z6818 u92 92),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3823⟩,⟨⟨(R u1 Z408 1),(R Z5073 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,(R (R Z5646 u112 112) u127 127),Z1321,Z1321⟩,⟨(R u113 Z2515 113),(R (R (R Z7432 u16 16) u80 80) u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4203⟩,⟨⟨Z564,(R (R Z5197 u84 84) u96 96),Z564,Z564⟩,⟨(R u93 Z1531 93),Z5974,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2970 u60 60),(R (R Z4552 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4840,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z992,(R (R (R Z5355 u39 39) u84 84) u103 103),Z992,Z992⟩,⟨(R u109 Z1906 109),Z6458,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3582⟩,⟨⟨Z300,(R (R Z4971 u39 39) u103 103),Z300,Z300⟩,⟨Z1172,(R Z5521 u96 96),Z1172,Z1172⟩,⟨(R u108 Z2272 108),(R (R (R Z6944 u16 16) u80 80) u123 123),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3880⟩,⟨⟨Z491,(R Z5097 u112 112),Z491,Z491⟩,⟨Z1370,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1370,Z1370⟩,⟨(R u49 Z2576 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4288 u84 84)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5221 u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1569 29),Z6062,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z3323,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4757 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z771 u80 80),(R (R (R Z5260 u39 39) u96 96) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1730,Z6198,Z1730,Z1730⟩,Z3393⟩,⟨⟨Z185,(R (R Z4897 u112 112) u127 127),Z185,Z185⟩,⟨(R u29 Z1050 29),(R Z5420 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1967,(R Z6658 u116 116),Z1967,Z1967⟩,Z3651⟩,⟨⟨Z353,(R Z5006 u96 96),Z353,Z353⟩,⟨Z1209,(R (R (R Z5565 u39 39) u103 103) u127 127),Z1209,Z1209⟩,⟨(R u109 Z2360 109),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z4016⟩,⟨⟨Z515,Z5132,Z515,Z515⟩,⟨(R u29 Z1468 29),(R (R Z5737 u96 96) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u126 Z2778 126),(R (R Z7637 u92 92) u116 116),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z4397⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4788 u84 84) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z900,(R Z5297 u127 127),Z900,Z900⟩,⟨(R Z1813 u103 103),(R (R (R Z6306 u16 16) u80 80) u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z3464⟩,⟨⟨Z261,Z4925,Z261,Z261⟩,⟨Z1118,(R (R Z5446 u39 39) u103 103),Z1118,Z1118⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R Z6783 u16 16) u80 80),(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,Z3761⟩,⟨⟨Z385,(R (R Z5050 u112 112) u127 127),Z385,Z385⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5607 u96 96) u127 127),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u49 Z2497 49),(R (R (R Z7409 u16 16) u80 80) u123 123),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z4120 u127 127)⟩,⟨⟨Z548,(R (R Z5166 u39 39) u103 103),Z548,Z548⟩,⟨(R u93 Z1491 93),(R (R Z5810 u112 112) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u56 Z2850 56),Z4488⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4814,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,(R Z5330 u84 84),Z941,Z941⟩,⟨Z1848,Z6362,Z1848,Z1848⟩,Z3528⟩,⟨⟨Z287,Z4952,Z287,Z287⟩,⟨Z1146,(R (R Z5481 u39 39) u103 103),Z1146,Z1146⟩,⟨(R Z2187 u122 122),(R Z6823 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3842⟩,⟨⟨Z455,(R Z5079 u84 84),Z455,Z455⟩,⟨Z1328,(R Z5656 u96 96),Z1328,Z1328⟩,⟨(R u49 Z2525 49),(R (R (R Z7439 u16 16) u80 80) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4254 u84 84)⟩,⟨⟨Z573,(R Z5202 u84 84),Z573,Z573⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5998,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z3016,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4848 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z996,(R (R Z5367 u84 84) u96 96),Z996,Z996⟩,⟨Z1928,(R Z6486 u123 123),Z1928,Z1928⟩,Z3595⟩,⟨⟨Z321,(R Z4980 u96 96),Z321,Z321⟩,⟨Z1191,(R Z5527 u112 112),Z1191,Z1191⟩,⟨(R u108 Z2283 108),Z6974,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3884⟩,⟨⟨Z497,Z5106,Z497,Z497⟩,⟨(R Z1407 u92 92),(R Z5692 u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2587 49),(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4316⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5230 u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1627 u16 16),Z6086,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z3328,(R Z4672 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4769,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,(R (R Z5267 u96 96) u127 127),Z776,Z776⟩,⟨Z1751,Z6238,Z1751,Z1751⟩,Z3427⟩,⟨⟨(R Z191 u84 84),Z4907,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1077 93),(R Z5430 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,(R (R Z6716 u16 16) u80 80),Z2041,Z2041⟩,Z3710⟩,⟨⟨Z359,(R (R Z5021 u39 39) u103 103),Z359,Z359⟩,⟨Z1213,(R Z5576 u127 127),Z1213,Z1213⟩,⟨(R u109 Z2364 109),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z4047 u127 127)⟩,⟨⟨Z522,(R (R (R Z5140 u39 39) u96 96) u103 103),Z522,Z522⟩,⟨(R u29 Z1472 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u56 Z2789 56),(R Z7646 u116 116),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z4423⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4794 u84 84) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,(R Z5313 u84 84),Z907,Z907⟩,⟨Z1818,(R (R Z6313 u16 16) u80 80),Z1818,Z1818⟩,Z3489⟩,⟨⟨Z265,Z4930,Z265,Z265⟩,⟨Z1127,(R Z5453 u127 127),Z1127,Z1127⟩,⟨(R u109 Z2115 109),(R (R (R Z6790 u16 16) u80 80) u122 122),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3767⟩,⟨⟨Z392,Z5060,Z392,Z392⟩,⟨(R u93 Z1286 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4134⟩,⟨⟨Z555,(R Z5173 u112 112),Z555,Z555⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5827 u39 39) u103 103) u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R u56 Z2862 56) u64 64),(R Z4520 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z980,(R (R Z5339 u84 84) u127 127),Z980,Z980⟩,⟨(R u108 Z1855 108),Z6402,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z3536⟩,⟨⟨Z291,Z4957,Z291,Z291⟩,⟨Z1154,Z5488,Z1154,Z1154⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6857 u116 116),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3849⟩,⟨⟨Z471,(R (R Z5083 u84 84) u112 112),Z471,Z471⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5664 u39 39) u103 103),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u49 Z2530 49),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z4265 u84 84)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5209,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1555 29),Z6034,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R (R Z4624 u39 39) u103 103)⟩⟩,⟨⟨⟨Z146,(R Z4852 u96 96),Z146,Z146⟩,⟨Z1000,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1000,Z1000⟩,⟨Z1937,Z6534,Z1937,Z1937⟩,Z3615⟩,⟨⟨Z329,Z4985,Z329,Z329⟩,⟨Z1197,(R (R (R Z5534 u39 39) u96 96) u103 103),Z1197,Z1197⟩,⟨(R u45 Z2306 45),(R (R (R Z7080 u16 16) u80 80) u123 123),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3980⟩,⟨⟨Z502,(R Z5110 u112 112),Z502,Z502⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z5711 u96 96),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u113 Z2613 113),(R Z7490 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4324⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5238,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6106,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,Z3339,Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4744,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z720 u80 80),(R Z5247 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6130,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3372⟩,⟨⟨Z164,(R (R Z4868 u39 39) u103 103),Z164,Z164⟩,⟨Z1005,(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),Z1005,Z1005⟩,⟨Z1951,Z6570,Z1951,Z1951⟩,Z3620⟩,⟨⟨Z343,(R (R Z4994 u39 39) u103 103),Z343,Z343⟩,⟨Z1202,(R (R Z5543 u39 39) u103 103),Z1202,Z1202⟩,⟨(R u109 Z2317 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3991⟩,⟨⟨Z507,Z5121,Z507,Z507⟩,⟨Z1419,(R (R Z5720 u96 96) u112 112),Z1419,Z1419⟩,⟨(R u113 Z2708 113),(R Z7572 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4344⟩⟩,⟨⟨⟨Z35,(R (R Z4776 u39 39) u103 103),Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5280 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,(R Z6270 u116 116),Z1762,Z1762⟩,Z3452⟩,⟨⟨(R u65 Z221 65),Z4912,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1098,(R (R Z5435 u39 39) u103 103),Z1098,Z1098⟩,⟨(R u56 Z2047 56),Z6740,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3735⟩,⟨⟨Z369,(R (R (R Z5031 u39 39) u103 103) u112 112),Z369,Z369⟩,⟨Z1218,Z5591,Z1218,Z1218⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R Z7340 u122 122),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,Z4073⟩,⟨⟨Z538,Z5150,Z538,Z538⟩,⟨(R u29 Z1483 29),(R (R (R Z5791 u39 39) u103 103) u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7733,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4802 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,(R (R (R Z5319 u39 39) u84 84) u103 103),Z929,Z929⟩,⟨Z1825,(R (R Z6330 u16 16) u80 80),Z1825,Z1825⟩,Z3498⟩,⟨⟨Z276,(R Z4940 u84 84),Z276,Z276⟩,⟨Z1137,(R (R Z5463 u96 96) u127 127),Z1137,Z1137⟩,⟨Z2156,Z6806,Z2156,Z2156⟩,Z3794⟩,⟨⟨Z402,Z5067,Z402,Z402⟩,⟨Z1307,(R Z5637 u127 127),Z1307,Z1307⟩,⟨(R u113 Z2512 113),(R (R (R Z7428 u16 16) u80 80) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z4188 u127 127)⟩,⟨⟨Z561,(R Z5193 u84 84),Z561,Z561⟩,⟨(R u29 Z1505 29),Z5915,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R (R Z2942 u122 122) u123 123) u125 125),(R Z4529 u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4830 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,(R (R Z5347 u84 84) u112 112),Z988,Z988⟩,⟨Z1871,Z6434,Z1871,Z1871⟩,Z3572⟩,⟨⟨Z297,(R Z4965 u127 127),Z297,Z297⟩,⟨Z1167,(R (R Z5513 u39 39) u103 103),Z1167,Z1167⟩,⟨(R u108 Z2224 108),(R (R Z6934 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3866⟩,⟨⟨Z478,Z5093,Z478,Z478⟩,⟨Z1360,(R Z5679 u127 127),Z1360,Z1360⟩,⟨(R u113 Z2555 113),(R (R (R Z7458 u16 16) u80 80) u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4280 u84 84)⟩,⟨⟨(R u108 Z606 108),Z5215,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1566 29),Z6050,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z3319,(R (R (R Z4632 u39 39) u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4753,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z5257 u127 127),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6154,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3384⟩,⟨⟨Z172,(R (R (R Z4878 u39 39) u103 103) u112 112),Z172,Z172⟩,⟨Z1009,(R (R Z5403 u84 84) u112 112),Z1009,Z1009⟩,⟨Z1962,(R Z6606 u116 116),Z1962,Z1962⟩,Z3642⟩,⟨⟨(R Z350 u103 103),(R Z5001 u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1206,(R (R Z5559 u39 39) u103 103),Z1206,Z1206⟩,⟨(R u109 Z2324 109),(R Z7227 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z4004⟩,⟨⟨Z511,Z5129,Z511,Z511⟩,⟨Z1427,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z1427,Z1427⟩,⟨(R u126 Z2768 126),(R Z7633 u92 92),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4785 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,(R (R (R Z5287 u39 39) u103 103) u112 112),Z883,Z883⟩,⟨Z1789,(R (R Z6301 u16 16) u80 80),Z1789,Z1789⟩,Z3460⟩,⟨⟨Z247,(R Z4920 u127 127),Z247,Z247⟩,⟨Z1114,(R Z5442 u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R Z6780 u16 16) u80 80),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,Z3758⟩,⟨⟨Z380,(R Z5041 u127 127),Z380,Z380⟩,⟨Z1230,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1230,Z1230⟩,⟨(R u49 Z2490 49),(R (R (R Z7400 u16 16) u80 80) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z4092 u39 39) u103 103)⟩,⟨⟨Z544,(R Z5160 u112 112),Z544,Z544⟩,⟨(R u93 Z1487 93),(R Z5801 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u56 Z2844 56),(R (R Z4483 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4808 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R (R Z5326 u84 84) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1837,Z6350,Z1837,Z1837⟩,Z3519⟩,⟨⟨Z284,(R Z4946 u84 84),Z284,Z284⟩,⟨Z1143,Z5475,Z1143,Z1143⟩,⟨(R u108 Z2164 108),Z6819,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3826⟩,⟨⟨(R u65 Z434 65),(R Z5074 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1322,(R Z5653 u96 96),Z1322,Z1322⟩,⟨(R u113 Z2516 113),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R (R Z4223 u39 39) u103 103)⟩,⟨⟨Z565,(R Z5199 u84 84),Z565,Z565⟩,⟨(R u93 Z1532 93),(R Z5986 u92 92),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2972 u60 60) u62 62),(R (R Z4558 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4841 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z993,(R (R Z5358 u84 84) u112 112),Z993,Z993⟩,⟨Z1924,Z6462,Z1924,Z1924⟩,Z3585⟩,⟨⟨Z302,Z4973,Z302,Z302⟩,⟨Z1180,(R (R Z5524 u39 39) u103 103),Z1180,Z1180⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6951,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3881⟩,⟨⟨Z492,(R Z5101 u127 127),Z492,Z492⟩,⟨Z1380,(R (R (R Z5686 u39 39) u103 103) u127 127),Z1380,Z1380⟩,⟨(R u49 Z2577 49),(R (R (R Z7465 u16 16) u80 80) u122 122),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R Z4292 u84 84)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5224 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1590 93),Z6066,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z3325,Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z772 u80 80),(R Z5261 u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1731,Z6202,Z1731,Z1731⟩,Z3395⟩,⟨⟨(R Z188 u84 84),Z4904,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1065,(R (R Z5423 u39 39) u103 103),Z1065,Z1065⟩,⟨Z1969,(R (R Z6666 u116 116) u123 123),Z1969,Z1969⟩,Z3672⟩,⟨⟨Z354,(R (R Z5007 u96 96) u112 112),Z354,Z354⟩,⟨(R u56 Z1210 56),Z5566,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7297 u16 16) u80 80),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R (R Z4019 u39 39) u103 103)⟩,⟨⟨Z518,(R Z5133 u112 112),Z518,Z518⟩,⟨(R u29 Z1469 29),(R (R Z5738 u96 96) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u126 Z2780 126),(R (R Z7640 u92 92) u122 122),(R u126 Z2780 126),(R u126 Z2780 126)⟩,(R Z4401 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4789 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z901,(R Z5298 u112 112),Z901,Z901⟩,⟨(R Z1814 u103 103),(R (R Z6309 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z3465⟩,⟨⟨Z262,(R Z4926 u96 96),Z262,Z262⟩,⟨Z1119,Z5447,Z1119,Z1119⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z6784 u16 16) u80 80),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3762⟩,⟨⟨Z386,(R Z5057 u84 84),Z386,Z386⟩,⟨Z1254,Z5610,Z1254,Z1254⟩,⟨(R u49 Z2502 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R Z4126 u84 84)⟩,⟨⟨Z550,(R (R (R Z5167 u39 39) u103 103) u112 112),Z550,Z550⟩,⟨(R u93 Z1493 93),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u56 Z2852 56),(R Z4493 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4815 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,(R (R (R Z5332 u39 39) u84 84) u103 103),Z959,Z959⟩,⟨(R u108 Z1849 108),Z6366,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z3530⟩,⟨⟨Z288,Z4953,Z288,Z288⟩,⟨Z1147,(R (R Z5482 u39 39) u103 103),Z1147,Z1147⟩,⟨Z2189,(R (R Z6833 u92 92) u116 116),Z2189,Z2189⟩,Z3843⟩,⟨⟨Z459,(R (R (R Z5080 u39 39) u84 84) u103 103),Z459,Z459⟩,⟨Z1341,(R Z5657 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2526 49),(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z4256 u84 84)⟩,⟨⟨Z579,(R (R Z5203 u84 84) u112 112),Z579,Z579⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6006 u116 116),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z3018,(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4849 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z997,(R (R (R Z5368 u84 84) u96 96) u112 112),Z997,Z997⟩,⟨Z1931,(R Z6498 u92 92),Z1931,Z1931⟩,Z3596⟩,⟨⟨(R Z323 u39 39),Z4981,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,(R Z5531 u127 127),Z1193,Z1193⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6984 u92 92),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3885⟩,⟨⟨Z498,(R (R Z5107 u39 39) u103 103),Z498,Z498⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5697 u127 127),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u49 Z2588 49),(R (R (R Z7481 u16 16) u80 80) u123 123),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4317⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5234 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1628 u64 64),(R Z6090 u122 122),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z3333,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4770,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5269 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,Z6246,Z1756,Z1756⟩,Z3430⟩,⟨⟨(R Z192 u84 84),Z4908,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1082 93),Z5431,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2043,Z6719,Z2043,Z2043⟩,Z3716⟩,⟨⟨Z360,Z5023,Z360,Z360⟩,⟨(R u56 Z1214 56),(R (R Z5580 u112 112) u127 127),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7304 u16 16) u80 80) u122 122),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,(R Z4048 u127 127)⟩,⟨⟨Z524,(R Z5141 u96 96),Z524,Z524⟩,⟨(R u29 Z1474 29),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u56 Z2792 56),(R Z7654 u116 116),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4798 u84 84) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,(R Z5314 u84 84),Z908,Z908⟩,⟨Z1819,(R (R Z6314 u16 16) u80 80),Z1819,Z1819⟩,Z3491⟩,⟨⟨Z266,Z4931,Z266,Z266⟩,⟨Z1128,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1128,Z1128⟩,⟨(R u109 Z2116 109),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3773⟩,⟨⟨Z395,Z5061,Z395,Z395⟩,⟨(R u93 Z1287 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7421 u16 16) u80 80) u123 123),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4141⟩,⟨⟨Z556,(R Z5177 u127 127),Z556,Z556⟩,⟨Z1500,(R (R (R (R Z5831 u39 39) u103 103) u112 112) u127 127),Z1500,Z1500⟩,(R (R u56 Z2864 56) u64 64),(R (R (R Z4521 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4825 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z983 u84 84),(R (R Z5341 u84 84) u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1857,Z6410,Z1857,Z1857⟩,Z3540⟩,⟨⟨Z293,(R (R Z4958 u39 39) u103 103),Z293,Z293⟩,⟨Z1155,(R Z5493 u127 127),Z1155,Z1155⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6886 u16 16) u80 80),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3850⟩,⟨⟨Z472,(R (R Z5087 u84 84) u127 127),Z472,Z472⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z5667 u112 112),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u49 Z2531 49),(R (R (R Z7450 u16 16) u80 80) u122 122),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z4268 u84 84)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5210,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1556 29),Z6038,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z3234 u47 47) u64 64),(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨Z158,(R (R Z4854 u96 96) u112 112),Z158,Z158⟩,⟨Z1001,(R Z5376 u84 84),Z1001,Z1001⟩,⟨Z1943,Z6538,Z1943,Z1943⟩,Z3616⟩,⟨⟨Z331,(R Z4986 u112 112),Z331,Z331⟩,⟨Z1198,(R Z5535 u96 96),Z1198,Z1198⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z7110,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,Z3984⟩,⟨⟨Z503,(R Z5114 u127 127),Z503,Z503⟩,⟨Z1414,(R (R Z5716 u96 96) u127 127),Z1414,Z1414⟩,⟨(R u113 Z2614 113),(R Z7495 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4328 u96 96)⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5239 u39 39) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6110 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z3351,Z4739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4750 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z5251,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3373⟩,⟨⟨Z165,(R Z4875 u127 127),Z165,Z165⟩,⟨Z1006,(R (R (R (R Z5396 u39 39) u84 84) u103 103) u127 127),Z1006,Z1006⟩,⟨Z1954,(R Z6578 u116 116),Z1954,Z1954⟩,Z3633⟩,⟨⟨Z347,Z4995,Z347,Z347⟩,⟨Z1203,(R (R Z5551 u39 39) u103 103),Z1203,Z1203⟩,⟨(R u109 Z2318 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3992⟩,⟨⟨Z508,(R Z5122 u112 112),Z508,Z508⟩,⟨Z1421,(R (R Z5724 u96 96) u127 127),Z1421,Z1421⟩,⟨(R u113 Z2714 113),(R Z7578 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4348⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4779 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5284 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R (R Z6294 u16 16) u80 80),Z1763,Z1763⟩,Z3454⟩,⟨⟨(R u65 Z226 65),(R (R Z4913 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,Z5436,Z1107,Z1107⟩,⟨(R u56 Z2049 56),(R (R Z6749 u16 16) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3737⟩,⟨⟨Z372,(R (R (R Z5035 u39 39) u103 103) u127 127),Z372,Z372⟩,⟨(R u56 Z1219 56),(R Z5593 u112 112),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R Z7341 u123 123),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,(R Z4080 u96 96)⟩,⟨⟨Z539,(R Z5156 u127 127),Z539,Z539⟩,⟨(R u93 Z1484 93),(R (R (R Z5795 u39 39) u103 103) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7742 u116 116),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,(R Z4468 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),(R Z5320 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1828,(R (R Z6331 u16 16) u80 80),Z1828,Z1828⟩,Z3500⟩,⟨⟨Z277,(R (R Z4941 u84 84) u96 96),Z277,Z277⟩,⟨Z1139,(R (R Z5465 u39 39) u103 103),Z1139,Z1139⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6807 u92 92),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3799⟩,⟨⟨(R Z403 u80 80),(R Z5068 u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1310,(R Z5638 u112 112),Z1310,Z1310⟩,⟨(R u113 Z2513 113),(R (R Z7429 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z4192 u84 84)⟩,⟨⟨Z562,(R Z5194 u84 84),Z562,Z562⟩,⟨(R u29 Z1506 29),Z5954,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2968 u60 60) u62 62),(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4837 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z5351 u84 84) u127 127),Z990,Z990⟩,⟨(R u45 Z1879 45),(R Z6450 u92 92),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z3575⟩,⟨⟨Z298,(R Z4968 u96 96),Z298,Z298⟩,⟨Z1169,(R Z5516 u112 112),Z1169,Z1169⟩,⟨(R u108 Z2270 108),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3868⟩,⟨⟨Z486,(R (R Z5094 u39 39) u103 103),Z486,Z486⟩,⟨Z1368,(R (R Z5680 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u113 Z2558 113),(R (R (R Z7459 u16 16) u80 80) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R (R Z4282 u39 39) u84 84) u103 103)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5216,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1567 29),Z6054,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z3320,(R (R (R Z4647 u39 39) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4754,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z748 u16 16) u47 47),(R Z5258 u96 96),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1723,Z6178,Z1723,Z1723⟩,Z3385⟩,⟨⟨Z178,(R (R (R Z4882 u39 39) u103 103) u127 127),Z178,Z178⟩,⟨Z1042,(R (R (R Z5411 u84 84) u112 112) u127 127),Z1042,Z1042⟩,⟨Z1963,Z6614,Z1963,Z1963⟩,Z3644⟩,⟨⟨(R Z351 u103 103),(R Z5003 u96 96),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1207,(R (R Z5560 u39 39) u103 103),Z1207,Z1207⟩,⟨(R u109 Z2326 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z4008 u96 96)⟩,⟨⟨Z512,(R (R Z5130 u39 39) u103 103),Z512,Z512⟩,⟨Z1430,(R (R (R (R Z5731 u39 39) u96 96) u103 103) u127 127),Z1430,Z1430⟩,⟨(R u126 Z2769 126),(R Z7634 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z4386⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4786 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z894,(R (R (R Z5291 u39 39) u103 103) u127 127),Z894,Z894⟩,⟨Z1811,(R (R Z6302 u16 16) u80 80),Z1811,Z1811⟩,Z3462⟩,⟨⟨Z250,Z4922,Z250,Z250⟩,⟨Z1116,(R Z5443 u96 96),Z1116,Z1116⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6781 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3759⟩,⟨⟨Z382,(R Z5042 u112 112),Z382,Z382⟩,⟨(R (R Z1251 u96 96) u120 120),(R Z5602 u96 96),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R u49 Z2492 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z4096⟩,⟨⟨Z545,(R Z5164 u127 127),Z545,Z545⟩,⟨(R u93 Z1489 93),(R Z5802 u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u56 Z2846 56),(R (R Z4484 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,(R Z4812 u127 127),Z88,Z88⟩,⟨Z934,(R Z5328 u84 84),Z934,Z934⟩,⟨Z1845,Z6354,Z1845,Z1845⟩,Z3524⟩,⟨⟨Z285,(R (R Z4947 u84 84) u112 112),Z285,Z285⟩,⟨Z1144,(R Z5476 u112 112),Z1144,Z1144⟩,⟨(R u108 Z2173 108),Z6820,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3829⟩,⟨⟨(R u65 Z440 65),(R Z5076 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,(R Z5654 u96 96),Z1323,Z1323⟩,⟨(R u113 Z2521 113),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z4224 u39 39) u103 103)⟩,⟨⟨Z567,(R (R (R Z5200 u39 39) u84 84) u103 103),Z567,Z567⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5990,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z3011,(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4842,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z994,(R (R Z5362 u84 84) u127 127),Z994,Z994⟩,⟨Z1925,(R Z6470 u116 116),Z1925,Z1925⟩,Z3589⟩,⟨⟨Z305,(R Z4974 u112 112),Z305,Z305⟩,⟨Z1181,Z5525,Z1181,Z1181⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6960 u92 92),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3882⟩,⟨⟨Z495,Z5103,Z495,Z495⟩,⟨Z1381,Z5687,Z1381,Z1381⟩,⟨(R u49 Z2578 49),(R (R (R Z7466 u16 16) u80 80) u123 123),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R (R Z4312 u84 84) u127 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5226,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1591 93),Z6070,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z3326,(R Z4655 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4760 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z773 u80 80),(R Z5262 u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1735,(R Z6210 u116 116),Z1735,Z1735⟩,Z3399⟩,⟨⟨Z189,(R Z4905 u84 84),Z189,Z189⟩,⟨(R u93 Z1070 93),Z5425,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1972,(R Z6690 u122 122),Z1972,Z1972⟩,Z3707⟩,⟨⟨Z356,(R (R Z5011 u96 96) u127 127),Z356,Z356⟩,⟨(R u56 Z1211 56),(R Z5567 u112 112),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2362 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R (R Z4020 u39 39) u103 103)⟩,⟨⟨Z519,(R Z5137 u127 127),Z519,Z519⟩,⟨(R u29 Z1470 29),(R (R Z5742 u96 96) u127 127),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2783 u120 120),(R (R Z7641 u92 92) u123 123),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4417 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4790 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z903,(R Z5302 u127 127),Z903,Z903⟩,⟨Z1815,(R (R Z6310 u16 16) u80 80),Z1815,Z1815⟩,Z3467⟩,⟨⟨Z263,Z4928,Z263,Z263⟩,⟨Z1121,Z5448,Z1121,Z1121⟩,⟨(R u45 Z2084 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3763⟩,⟨⟨Z389,Z5058,Z389,Z389⟩,⟨(R u29 Z1255 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u49 Z2505 49),(R (R (R Z7412 u16 16) u80 80) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z4128 u84 84)⟩,⟨⟨Z551,(R (R (R Z5171 u39 39) u103 103) u127 127),Z551,Z551⟩,⟨(R u93 Z1494 93),(R (R (R Z5822 u39 39) u103 103) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u56 Z2853 56),(R Z4512 u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,(R Z5333 u84 84),Z960,Z960⟩,⟨Z1851,(R Z6378 u116 116),Z1851,Z1851⟩,Z3531⟩,⟨⟨Z289,Z4954,Z289,Z289⟩,⟨Z1148,(R (R (R Z5483 u39 39) u103 103) u112 112),Z1148,Z1148⟩,⟨Z2205,Z6840,Z2205,Z2205⟩,Z3847⟩,⟨⟨Z465,(R Z5081 u84 84),Z465,Z465⟩,⟨Z1350,(R (R Z5658 u96 96) u112 112),Z1350,Z1350⟩,⟨(R u49 Z2528 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z4258 u84 84)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5207 u84 84) u127 127),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1553,Z6014,Z1553,Z1553⟩,(R Z3023 u60 60),Z4595⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4850 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z998,(R (R (R Z5372 u84 84) u96 96) u127 127),Z998,Z998⟩,⟨Z1934,(R Z6502 u92 92),Z1934,Z1934⟩,Z3613⟩,⟨⟨(R Z326 u39 39),Z4982,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1195,(R Z5532 u96 96),Z1195,Z1195⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z7070 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3886⟩,⟨⟨Z499,Z5108,Z499,Z499⟩,⟨(R (R Z1409 u92 92) u123 123),(R (R Z5701 u112 112) u127 127),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u49 Z2589 49),(R (R (R Z7484 u16 16) u80 80) u123 123),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4320⟩,⟨⟨Z671,Z5235,Z671,Z671⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6094 u123 123),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z3335,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4772,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5276 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,Z6254,Z1759,Z1759⟩,Z3434⟩,⟨⟨(R Z193 u84 84),Z4909,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1083 93),(R Z5432 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u56 Z2044 56),Z6723,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3718⟩,⟨⟨Z363,(R Z5028 u127 127),Z363,Z363⟩,⟨Z1215,(R Z5587 u96 96),Z1215,Z1215⟩,⟨(R u109 Z2421 109),(R (R (R Z7305 u16 16) u80 80) u123 123),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z4052⟩,⟨⟨Z525,(R Z5142 u96 96),Z525,Z525⟩,⟨(R u29 Z1475 29),(R (R (R Z5767 u39 39) u103 103) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u56 Z2796 56),(R Z7661 u116 116),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z5316 u84 84) u96 96),Z926,Z926⟩,⟨Z1821,(R (R Z6315 u16 16) u80 80),Z1821,Z1821⟩,Z3493⟩,⟨⟨Z267,(R Z4932 u112 112),Z267,Z267⟩,⟨Z1131,(R Z5457 u96 96),Z1131,Z1131⟩,⟨(R u109 Z2121 109),Z6793,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3774⟩,⟨⟨Z398,(R Z5062 u96 96),Z398,Z398⟩,⟨(R u93 Z1292 93),(R (R (R Z5627 u39 39) u103 103) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z4148 u96 96)⟩,⟨⟨Z557,(R Z5178 u112 112),Z557,Z557⟩,⟨(R u29 Z1501 29),(R Z5842 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R u56 Z2865 56) u64 64),(R (R (R Z4523 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4826,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z984 u84 84),(R Z5343 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u108 Z1859 108),Z6414,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3564⟩,⟨⟨Z294,Z4959,Z294,Z294⟩,⟨Z1158,(R Z5494 u112 112),Z1158,Z1158⟩,⟨(R u108 Z2217 108),Z6889,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3854⟩,⟨⟨Z475,Z5088,Z475,Z475⟩,⟨(R (R Z1357 u92 92) u122 122),(R (R Z5672 u39 39) u103 103),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u49 Z2532 49),(R (R (R Z7451 u16 16) u80 80) u123 123),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4274 u84 84)⟩,⟨⟨Z593,(R Z5211 u96 96),Z593,Z593⟩,⟨(R u29 Z1557 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R (R Z3235 u47 47) u64 64),(R (R Z4628 u39 39) u103 103)⟩⟩,⟨⟨⟨Z159,(R (R Z4858 u96 96) u127 127),Z159,Z159⟩,⟨Z1002,(R (R Z5381 u84 84) u127 127),Z1002,Z1002⟩,⟨(R Z1946 u46 46),(R Z6546 u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3617⟩,⟨⟨Z332,(R Z4990 u127 127),Z332,Z332⟩,⟨Z1199,(R Z5536 u96 96),Z1199,Z1199⟩,⟨(R u109 Z2313 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3986 u84 84)⟩,⟨⟨Z504,Z5117,Z504,Z504⟩,⟨Z1415,(R (R (R Z5717 u39 39) u96 96) u103 103),Z1415,Z1415⟩,⟨(R u113 Z2617 113),(R Z7501 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5241,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6114,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3352,(R Z4740 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4751,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z722,Z5252,Z722,Z722⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6138,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3375⟩,⟨⟨Z166,(R (R Z4876 u39 39) u103 103),Z166,Z166⟩,⟨Z1007,(R (R Z5398 u84 84) u112 112),Z1007,Z1007⟩,⟨Z1956,Z6586,Z1956,Z1956⟩,Z3639⟩,⟨⟨(R Z348 u103 103),Z4996,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1204,Z5553,Z1204,Z1204⟩,⟨(R u109 Z2319 109),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3996⟩,⟨⟨Z509,(R Z5126 u127 127),Z509,Z509⟩,⟨Z1424,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1424,Z1424⟩,⟨Z2734,(R (R Z7582 u92 92) u116 116),Z2734,Z2734⟩,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4783 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5285 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R (R Z6295 u16 16) u80 80),Z1765,Z1765⟩,Z3455⟩,⟨⟨(R u65 Z227 65),Z4915,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,Z5437,Z1108,Z1108⟩,⟨(R u56 Z2050 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3741⟩,⟨⟨(R Z377 u16 16),Z5036,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1220 56),(R Z5597 u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z7398 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z4087⟩,⟨⟨Z541,(R (R Z5157 u39 39) u103 103),Z541,Z541⟩,⟨(R u93 Z1485 93),Z5796,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u56 Z2841 56),(R Z7770 u116 116),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4469 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4804,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),(R Z5321 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1830,(R (R Z6334 u16 16) u80 80),Z1830,Z1830⟩,Z3505⟩,⟨⟨Z281,(R Z4943 u84 84),Z281,Z281⟩,⟨Z1140,(R (R Z5473 u39 39) u103 103),Z1140,Z1140⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6812 u116 116),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3800⟩,⟨⟨(R Z404 u80 80),(R Z5072 u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1311,(R Z5642 u127 127),Z1311,Z1311⟩,⟨(R u113 Z2514 113),(R (R Z7430 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4196⟩,⟨⟨Z563,(R Z5196 u84 84),Z563,Z563⟩,⟨(R u29 Z1508 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2969 u60 60) u62 62),(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4838 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z991,(R Z5353 u84 84),Z991,Z991⟩,⟨(R u45 Z1880 45),Z6454,(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z3581⟩,⟨⟨Z299,Z4970,Z299,Z299⟩,⟨Z1170,(R Z5520 u127 127),Z1170,Z1170⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3875⟩,⟨⟨Z488,Z5096,Z488,Z488⟩,⟨Z1369,(R (R Z5681 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2575,(R (R (R Z7462 u16 16) u80 80) u116 116),Z2575,Z2575⟩,(R (R (R Z4284 u39 39) u84 84) u103 103)⟩,⟨⟨Z618,(R Z5217 u112 112),Z618,Z618⟩,⟨(R u29 Z1568 29),Z6055,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z3321,(R (R (R Z4648 u39 39) u103 103) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z768,(R Z5259 u96 96),Z768,Z768⟩,⟨Z1729,Z6194,Z1729,Z1729⟩,Z3390⟩,⟨⟨Z180,(R Z4888 u127 127),Z180,Z180⟩,⟨(R u29 Z1044 29),Z5419,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,(R Z6622 u123 123),Z1966,Z1966⟩,Z3649⟩,⟨⟨(R Z352 u103 103),(R (R (R Z5004 u39 39) u96 96) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u56 Z1208 56),(R (R (R Z5561 u39 39) u103 103) u112 112),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7295 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z4012⟩,⟨⟨Z513,Z5131,Z513,Z513⟩,⟨(R Z1437 u60 60),(R Z5732 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u126 Z2777 126),(R Z7635 u92 92),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R (R Z4392 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4787 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R Z5293 u112 112),Z897,Z897⟩,⟨(R Z1812 u103 103),(R (R Z6303 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z3463⟩,⟨⟨Z255,Z4924,Z255,Z255⟩,⟨Z1117,Z5445,Z1117,Z1117⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3760⟩,⟨⟨Z383,(R Z5046 u127 127),Z383,Z383⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R Z5603 u96 96) u112 112),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨(R u49 Z2496 49),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z4097⟩,⟨⟨Z546,(R (R Z5165 u39 39) u103 103),Z546,Z546⟩,⟨(R u93 Z1490 93),(R Z5806 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u56 Z2847 56),Z4487⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z5329 u84 84) u96 96),Z936,Z936⟩,⟨(R u108 Z1846 108),(R Z6358 u92 92),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z3527⟩,⟨⟨Z286,(R (R Z4951 u84 84) u127 127),Z286,Z286⟩,⟨Z1145,(R Z5480 u127 127),Z1145,Z1145⟩,⟨(R u108 Z2177 108),Z6821,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3830⟩,⟨⟨(R u65 Z446 65),(R (R Z5077 u84 84) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1327,Z1327⟩,⟨(R u49 Z2524 49),(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z4227⟩,⟨⟨Z568,(R Z5201 u84 84),Z568,Z568⟩,⟨(R u93 Z1534 93),Z5994,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z3012,Z4568⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4844 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z995,(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),Z995,Z995⟩,⟨Z1927,Z6478,Z1927,Z1927⟩,Z3591⟩,⟨⟨Z308,(R Z4978 u127 127),Z308,Z308⟩,⟨Z1184,Z5526,Z1184,Z1184⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6971 u92 92),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3883⟩,⟨⟨Z496,(R Z5104 u96 96),Z496,Z496⟩,⟨Z1383,(R Z5688 u112 112),Z1383,Z1383⟩,⟨(R u49 Z2579 49),(R (R (R (R Z7476 u16 16) u80 80) u116 116) u122 122),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4314⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5227 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),(R Z6078 u116 116),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z3327,(R Z4671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4767 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z774 u80 80),(R (R Z5263 u96 96) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1736,Z6218,Z1736,Z1736⟩,Z3422⟩,⟨⟨(R Z190 u84 84),Z4906,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1076 93),(R Z5426 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,Z3708⟩,⟨⟨Z357,Z5014,Z357,Z357⟩,⟨Z1212,(R Z5572 u112 112),Z1212,Z1212⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7299 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R Z4045 u127 127)⟩,⟨⟨Z520,(R Z5139 u96 96),Z520,Z520⟩,⟨(R u29 Z1471 29),(R (R (R Z5746 u96 96) u112 112) u127 127),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2787,Z7643,Z2787,Z2787⟩,Z4421⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4791 u39 39) u84 84) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,(R (R Z5306 u112 112) u127 127),Z906,Z906⟩,⟨(R Z1817 u103 103),(R (R Z6311 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3488⟩,⟨⟨Z264,(R (R Z4929 u39 39) u103 103),Z264,Z264⟩,⟨Z1125,(R Z5449 u112 112),Z1125,Z1125⟩,⟨(R u109 Z2110 109),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3764⟩,⟨⟨Z391,Z5059,Z391,Z391⟩,⟨(R u93 Z1281 93),Z5619,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2506 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4133⟩,⟨⟨Z554,Z5172,Z554,Z554⟩,⟨(R u93 Z1496 93),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u56 Z2859 56),(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4818 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,(R (R Z5335 u84 84) u112 112),Z979,Z979⟩,⟨(R u108 Z1853 108),Z6386,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z3533⟩,⟨⟨Z290,(R Z4955 u96 96),Z290,Z290⟩,⟨Z1152,(R (R (R Z5487 u39 39) u103 103) u127 127),Z1152,Z1152⟩,⟨Z2209,Z6848,Z2209,Z2209⟩,Z3848⟩,⟨⟨Z466,(R Z5082 u84 84),Z466,Z466⟩,⟨(R Z1354 u92 92),(R (R Z5662 u96 96) u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u49 Z2529 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4264 u84 84)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5208,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1554 29),Z6030,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u45 (R u29 Z3121 29) 45),(R (R Z4623 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4851 u39 39) u96 96) u103 103),Z141,Z141⟩,⟨Z999,(R Z5373 u84 84),Z999,Z999⟩,⟨Z1936,(R (R Z6510 u92 92) u116 116),Z1936,Z1936⟩,Z3614⟩,⟨⟨Z328,(R (R Z4983 u39 39) u103 103),Z328,Z328⟩,⟨Z1196,(R Z5533 u96 96),Z1196,Z1196⟩,⟨(R (R u108 Z2290 108) u112 112),(R (R Z7074 u16 16) u80 80),(R (R u108 Z2290 108) u112 112),(R (R u108 Z2290 108) u112 112)⟩,Z3976⟩,⟨⟨Z501,Z5109,Z501,Z501⟩,⟨(R (R Z1410 u92 92) u123 123),(R (R (R Z5709 u39 39) u96 96) u103 103),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4321⟩,⟨⟨(R Z692 u16 16),(R Z5236 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6102,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z3337,(R Z4735 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4773 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5277 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1760,Z6258,Z1760,Z1760⟩,Z3437⟩,⟨⟨(R u1 Z195 1),(R Z4910 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z5433,Z1091,Z1091⟩,⟨Z2045,(R (R Z6733 u16 16) u80 80),Z2045,Z2045⟩,Z3719⟩,⟨⟨Z365,(R (R Z5029 u39 39) u103 103),Z365,Z365⟩,⟨(R u56 Z1216 56),Z5589,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R (R (R Z2433 u103 103) u112 112) u127 127),(R Z7332 u92 92),(R (R (R Z2433 u103 103) u112 112) u127 127),(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,(R Z4060 u84 84)⟩,⟨⟨Z531,(R (R Z5143 u96 96) u112 112),Z531,Z531⟩,⟨(R u29 Z1476 29),(R Z5773 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7663,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R (R Z4439 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R Z5317 u84 84),Z927,Z927⟩,⟨Z1822,(R (R Z6318 u16 16) u80 80),Z1822,Z1822⟩,Z3495⟩,⟨⟨Z270,(R Z4936 u127 127),Z270,Z270⟩,⟨Z1133,(R Z5458 u96 96),Z1133,Z1133⟩,⟨Z2136,(R Z6795 u92 92),Z2136,Z2136⟩,Z3780⟩,⟨⟨(R Z400 u80 80),Z5064,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1293 93),(R (R (R Z5631 u39 39) u103 103) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2510 113),(R (R Z7425 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z4159 u39 39) u103 103)⟩,⟨⟨Z558,(R Z5182 u127 127),Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z5846 u112 112) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R u56 Z2866 56) u64 64),(R (R (R Z4524 u39 39) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4827 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z985 u84 84),(R (R (R Z5344 u39 39) u84 84) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u108 Z1862 108),Z6418,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3566⟩,⟨⟨Z295,Z4960,Z295,Z295⟩,⟨Z1160,(R Z5498 u127 127),Z1160,Z1160⟩,⟨(R u108 Z2219 108),Z6893,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3857⟩,⟨⟨Z476,Z5089,Z476,Z476⟩,⟨(R Z1358 u122 122),Z5673,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2548,(R (R Z7453 u16 16) u80 80),Z2548,Z2548⟩,(R Z4276 u84 84)⟩,⟨⟨(R u108 Z595 108),Z5213,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1564 29),(R (R Z6043 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z3237 u47 47),(R (R (R Z4629 u39 39) u103 103) u112 112)⟩⟩,⟨⟨⟨Z162,Z4859,Z162,Z162⟩,⟨Z1003,(R (R Z5385 u84 84) u112 112),Z1003,Z1003⟩,⟨(R Z1948 u46 46),Z6554,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3618⟩,⟨⟨Z334,(R Z4991 u96 96),Z334,Z334⟩,⟨Z1200,(R (R Z5537 u96 96) u112 112),Z1200,Z1200⟩,⟨(R u109 Z2314 109),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3988 u84 84)⟩,⟨⟨Z505,(R (R Z5119 u39 39) u103 103),Z505,Z505⟩,⟨Z1416,(R Z5718 u96 96),Z1416,Z1416⟩,⟨(R Z2652 u60 60),(R (R Z7516 u92 92) u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4341⟩,⟨⟨(R Z718 u80 80),(R Z5242 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6118,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3357,Z4742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23720 ok23720)
