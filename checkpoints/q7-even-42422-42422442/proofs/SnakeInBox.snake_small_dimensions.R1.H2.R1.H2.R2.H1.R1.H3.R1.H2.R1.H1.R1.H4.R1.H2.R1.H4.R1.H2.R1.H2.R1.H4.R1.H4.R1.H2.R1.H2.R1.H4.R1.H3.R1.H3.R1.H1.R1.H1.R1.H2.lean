import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s32967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 57349) (lf 57349)) (node (lf 123155906789520) (lf 1135039060579942512) (lf 123155906789520) (lf 123155906789520)) (node (lf 1564735) (lf 1008922871206674496) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 90169885884436) (lf 6376054815) (lf 6376054815))) (node (node (lf 7305658333200028598407) (lf 3473729) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160359) (lf 95667980976156) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564237449) (lf 972854493581082636) (lf 14564237449) (lf 14564237449)) (node (lf 7449927719) (lf 9076680879959936892964) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 3391869) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9298239963929923944478) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 972885277557686299) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 8781695115361749106744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782145171) (lf 11544059948) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 954858784151830574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 82472767504396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1103514964915290292))) (node (node (node (lf 1335435) (lf 3457297) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 6198817656675055681552) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 8265096220299510841420) (lf 17114325151) (lf 17114325151)) (node (lf 15101321433) (lf 7969822183543728963604) (lf 15101321433) (lf 15101321433))) (node (node (lf 1006739467) (lf 3391821) (lf 1006739467) (lf 1006739467)) (node (lf 3154468875) (lf 7822338307344378200092) (lf 3154468875) (lf 3154468875)) (node (lf 44535388921925) (lf 16845553686) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621357445551800420) (lf 972868784883367974) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9346855575561) (lf 1135014318145765392) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 954855485616947240) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 5460875831733246869512) (lf 134704738771155) (lf 134704738771155)) (lf 16040943791)) (node (node (lf 3825377289) (lf 100060054945846) (lf 3825377289) (lf 3825377289)) (node (lf 101717040857256) (lf 138550143057966) (lf 101717040857256) (lf 101717040857256)) (node (lf 761939) (lf 9395896332) (lf 761939) (lf 761939)) (lf 135805189939383))) (node (node (node (lf 9463472261) (lf 3473695) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 98965710602256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953868503918561476612) (lf 138552693194836) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925315) (lf 10066984982) (lf 1925315) (lf 1925315))) (node (node (lf 81000833945388945089052676) (lf 3277145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11068532865973856010252) (lf 7822176178857304195102) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464516) (lf 12348489755) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 13288210502) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 139649252048936) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 91268592222216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107241)) (node (node (lf 1269899) (lf 139646432993344) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 117659824472116) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 1098955282677628940) (lf 1826971) (lf 1826971)) (lf 139104664527069))) (node (node (node (lf 1543626759) (lf 3359023) (lf 1543626759) (lf 1543626759)) (node (lf 1384489) (lf 139647641436176) (lf 1384489) (lf 1384489)) (node (lf 12027736550504384708614) (lf 139654889193596) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 7231871364596804927524) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 3260777) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142112669538808283150) (lf 954849988058808350) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130856783495310) (lf 15973179502) (lf 130856783495310) (lf 130856783495310)) (node (lf 139104127639725) (lf 134156257230956) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 1144001175226966046) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107957927) (lf 7896125292435443646508) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 9002839845076273135624) (lf 119311441748167) (lf 119311441748167)) (lf 2007157)) (node (node (lf 10551960982613777399830) (lf 14362001475) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 7896161326730020814902) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 7969732108252646506510) (lf 6241755165) (lf 6241755165)) (lf 8523849841)))) (node (node (node (node (lf 548871) (lf 3178761) (lf 548871) (lf 548871)) (node (lf 319523) (lf 16912449571) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 1144030862041055296) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 91269397528596) (lf 17114603743) (lf 17114603743))) (node (node (lf 2751537157) (lf 3195205) (lf 2751537157) (lf 2751537157)) (node (lf 128104447385737) (lf 7896017197248293535772) (lf 128104447385737) (lf 128104447385737)) (node (lf 118760544960648) (lf 747682759824424974) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040927463) (lf 9076770951952484466724) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938927759) (lf 3359103) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 9372080983420424912926) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1130538759554515012) (lf 1744981) (lf 1744981)) (node (lf 69826572574767) (lf 1044943972181082182) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 819742003734659206) (lf 95668450885678) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 11677466670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 6125057699778824273932) (lf 1777753) (lf 1777753)) (lf 69826975260759))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 7895963147455695224848) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9371909871923351961676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 6125057705276382412822) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 3244369) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 8265096193911231774748) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 747687708499165220) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800360) (lf 12348686392) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 1224988445433233416) (lf 756694358065217564) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973740181) (lf 7822338313941447966760) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319253) (lf 81372987424776) (lf 134704470319253) (lf 134704470319253)) (lf 17114718383)) (node (node (lf 1261038683465875464) (lf 112155286855744) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12416614568) (lf 100067638165556) (lf 12416614568) (lf 12416614568)) (node (lf 778315) (lf 134149814779916) (lf 778315) (lf 778315)) (lf 1112522164304265398))) (node (node (node (lf 10000375941) (lf 3195173) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 9664200720) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295867589) (lf 9371954913417183887446) (lf 14295867589) (lf 14295867589)) (node (lf 8929278100447367282850) (lf 130851950936086) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 3539291) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460010125) (lf 94568603549726) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 13154607172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 135253218738246) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 14161436819) (lf 14161436819)) (node (lf 9002839869819446395028) (lf 7822230229749414133804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (lf 16175186156)) (node (node (lf 10478164998020038606868) (lf 1080976073842098252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564843) (lf 9371954894725486215220) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 9076842996352382992396) (lf 2056395) (lf 2056395)) (lf 1139548161054572732))) (node (node (node (lf 4764917767) (lf 3424565) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174537) (lf 86871887822876) (lf 31338833174537) (lf 31338833174537)) (node (lf 1630343) (lf 882780298318929928) (lf 1630343) (lf 1630343)) (node (lf 16443613413) (lf 11006509092) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582794) (lf 3285391) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328850567594819598) (lf 1134993975837982750) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418129) (lf 16510050422) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057823917) (lf 882806687403638840) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087049461892) (lf 810740302842593320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 9298113870836938735660) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 6789041407241773760524) (lf 122610110881943) (lf 122610110881943)) (lf 13724936101522781798484)) (node (node (lf 14966579351) (lf 1080987068958376032) (lf 14966579351) (lf 14966579351)) (node (lf 4094074909) (lf 117659958689846) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 9530114062) (lf 16980386013) (lf 16980386013)) (lf 8523751489)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 17046986878) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 1135024762163740736) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 108861583835156) (lf 14967038111) (lf 14967038111))) (node (node (lf 9731907719) (lf 3162439) (lf 9731907719) (lf 9731907719)) (node (lf 1044928033423917192) (lf 8264961085922410414108) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 16845537300) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 107763280150566) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480971) (lf 89619861864464) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 810740296198815784) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 1130533264412213352) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203907735783) (lf 1108013059601662032) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386419851398) (lf 13087653934) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737953558569) (lf 7896161322331974303790) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 7969732107153134878732) (lf 6510288981) (lf 6510288981)) (lf 65427854778423))) (node (node (node (lf 2483101701) (lf 3391773) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 8855211853688846254096) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 138552156323916) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 7969732112650693017622) (lf 1990885) (lf 1990885))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1417261) (lf 117658213859356) (lf 1417261) (lf 1417261)) (node (lf 100344237589254090412032012) (lf 1130531060825522212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 130854232637496) (lf 15638257833) (lf 15638257833))) (node (node (lf 9731956877) (lf 89620667170844) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 117659019165736) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307415701) (lf 8707529810309797806088) (lf 119311307415701) (lf 119311307415701)) (lf 62129856946257)) (node (node (lf 1261056277933621256) (lf 131948912074816) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1007677) (lf 1144013269854847028) (lf 1007677) (lf 1007677)) (node (lf 1827037) (lf 828739302619283468) (lf 1827037) (lf 1827037)) (lf 1040507))) (node (node (node (lf 13221666949) (lf 3162407) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 9298077826646756917264) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295801989) (lf 138552827412566) (lf 14295801989) (lf 14295801989)) (node (lf 7047258181) (lf 7305739397988488773654) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 7822230222052832739358) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681615) (lf 1269840) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930605) (lf 15972810832) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5704491029) (lf 89620801388574) (lf 5704491029) (lf 5704491029)) (node (lf 31339772796967) (lf 954857684640202796) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 129751499767816) (lf 65426781003847) (lf 65426781003847)) (lf 7986913395)) (node (node (lf 14832345237) (lf 1135019269370642508) (lf 14832345237) (lf 14832345237)) (node (lf 1466523) (lf 139650057355316) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 666610815545278478) (lf 6510321749) (lf 6510321749)) (lf 8523800687))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999397) (lf 7822176177757792567324) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430036103) (lf 1130494775330652172) (lf 14430036103) (lf 14430036103)) (node (lf 16443547813) (lf 130852890460196) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226315) (lf 3309941) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015105872015) (lf 7896161313535881281566) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271052884082704) (lf 1130522266074546232) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 139104127590605) (lf 9076689898154307928120) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080563219) (lf 1008898686447255592) (lf 2080563219) (lf 2080563219)) (node (lf 135802102669463) (lf 9371954890327439704108) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 81373255860236) (lf 135804116164807) (lf 135804116164807)) (lf 139104664576181)) (node (node (lf 8191210140077751713934) (lf 1135030259721961539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 138550679928886) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 9002839848374808018958) (lf 14832803997) (lf 14832803997)) (lf 8389402689)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1144052856904466556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 16107044928) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 129752305074196) (lf 1843297) (lf 1843297))) (node (node (lf 11342520453) (lf 3293511) (lf 11342520453) (lf 11342520453)) (node (lf 1400875) (lf 1080949679992602652) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 972858891627593748) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 127554489745446) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 1008885487811190800) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 98967321215016) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 76974940848136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140203907735727)) (node (node (lf 5972877333) (lf 954862087988478004) (lf 5972877333) (lf 5972877333)) (node (lf 4362543157) (lf 9371909855430677545006) (lf 4362543157) (lf 4362543157)) (node (lf 15101272279) (lf 7969741114352389636108) (lf 15101272279) (lf 15101272279)) (lf 135805995245751))) (node (node (node (lf 4630618117) (lf 3522845) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 95667175669776) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 9076545764274534137878) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3408215) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068316684945203691532) (lf 131951865233436) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886871693) (lf 1130522264866586662) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145129) (lf 13153992772) (lf 16175145129) (lf 16175145129))) (node (node (lf 1204243) (lf 918841536836894748) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 131952670539816) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 7969669054559328321544) (lf 134705007206549) (lf 134705007206549)) (lf 7584194665)) (node (node (lf 221203) (lf 1597504) (lf 221203) (lf 221203)) (node (lf 417835) (lf 9298077846437966217268) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 882782498147827724) (lf 1810587) (lf 1810587)) (lf 2056427))) (node (node (node (lf 1006706695) (lf 3457321) (lf 1006706695) (lf 1006706695)) (node (lf 8486322024707362447522) (lf 123154966773776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 138553498501216) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 9076626829067826954262) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062952877763625100) (lf 8264961087021922041886) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130856783528134) (lf 15570526312) (lf 130856783528134) (lf 130856783528134)) (node (lf 139104396091627) (lf 135254426697816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670547) (lf 10603749406) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 11543248940) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 7305739390291907379208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577880275)) (node (node (lf 8117414155484147122316) (lf 14228414548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 12214337590) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 6125057700878335901710) (lf 6241820749) (lf 6241820749)) (lf 1148555360443678910))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335525) (lf 7895981168451274506268) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143175) (lf 882782497342185484) (lf 15638143175) (lf 15638143175)) (node (lf 7986815079) (lf 8560118002699601379364) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879765196810) (lf 3342711) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1071961176664260774) (lf 117658348077086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 891820483057057819) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 1071957873766563896) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838921751) (lf 918828892922937388) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322663) (lf 98967723868206) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976533143) (lf 666609716033650700) (lf 122609976533143) (lf 122609976533143)) (lf 139104664330421)) (node (node (lf 15100780689) (lf 16107462768) (lf 15100780689) (lf 15100780689)) (node (lf 12684992669) (lf 1080976068271767616) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 6789077440436839301140) (lf 6510338135) (lf 6510338135)) (lf 3195139))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 15033680016) (lf 1144046257687216240) (lf 15033680016) (lf 15033680016)) (node (lf 4362592311) (lf 1080980466318344256) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 7231862348601457147924) (lf 8523603999) (lf 8523603999))) (node (node (lf 1122313) (lf 3522881) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 810733699129049116) (lf 128104447402121) (lf 128104447402121)) (node (lf 15637979273) (lf 1130531059214909452) (lf 15637979273) (lf 15637979273)) (node (lf 7986798663) (lf 7969885242734605287460) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365063) (lf 3416479) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 9372026940224896368670) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130522266879852612) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 8781713129760258621496) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488007) (lf 11543273516) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 963865983540789294) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 6789077436038792790028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9298262528114529304756))) (node (node (node (lf 1597579) (lf 3424531) (lf 1597579) (lf 1597579)) (node (lf 99517145063557) (lf 6715326490739862650896) (lf 99517145063557) (lf 99517145063557)) (node (lf 1144019320927797406) (lf 8855392030659290234956) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305049) (lf 8560117993903508357140) (lf 15101305049) (lf 15101305049))) (node (node (lf 5033517067) (lf 3457357) (lf 5033517067) (lf 5033517067)) (node (lf 7181033515) (lf 8265060165114212745244) (lf 7181033515) (lf 7181033515)) (node (lf 44535388921869) (lf 828744798566572054) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 1107976775717748774) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44531361898509) (lf 1144003925214478352) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 963862685005905960) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307530389) (lf 78074452492296) (lf 119311307530389) (lf 119311307530389)) (lf 17114718439)) (node (node (lf 5972860937) (lf 12215148598) (lf 5972860937) (lf 5972860937)) (node (lf 12416630964) (lf 139649654702126) (lf 12416630964) (lf 12416630964)) (node (lf 761931) (lf 118756651761676) (lf 761931) (lf 761931)) (lf 1144050111280365782))) (node (node (node (lf 10000343173) (lf 3490079) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 9371756716550672252944) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940561512599404548) (lf 139652204838996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 118757322850326) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 92369580261406) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 12349300792) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 118760544075846) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 6789149491433807593480) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507124990184)) (node (node (lf 1286173) (lf 139651063988288) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 9371909858729212428340) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1107962482066587660) (lf 1728715) (lf 1728715)) (lf 139104127525053))) (node (node (node (lf 2617368583) (lf 3457327) (lf 2617368583) (lf 2617368583)) (node (lf 31338833174565) (lf 6641539521041959993372) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 1269883) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 101166076067876) (lf 16443580645) (lf 16443580645))) (node (node (lf 6346382602072256233604) (lf 3309929) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142328850567594852390) (lf 963857187447767070) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770662473870) (lf 16846274670) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130307900154029) (lf 135255768875116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 810733704834072708) (lf 1144021518340046878) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 112161729380396) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415315) (lf 1107960283043332104) (lf 135804250415315) (lf 135804250415315)) (lf 64329148440629)) (node (node (lf 10551960982613777399822) (lf 1144031966183538774) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 116560447045686) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 91268994875406) (lf 8389369885) (lf 8389369885)) (lf 8523849825)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 16912769148) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 1008923970718318656) (lf 4228309039) (lf 4228309039)) (node (lf 15101321375) (lf 9076545763175022510100) (lf 15101321375) (lf 15101321375))) (node (node (lf 2751602697) (lf 3227973) (lf 2751602697) (lf 2751602697)) (node (lf 128105521160329) (lf 98966515908636) (lf 128105521160329) (lf 128105521160329)) (node (lf 127556637982856) (lf 10403037198) (lf 127556637982856) (lf 127556637982856)) (node (lf 16577798375) (lf 9003056033251550101540) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 3383707) (lf 10671497359) (lf 10671497359)) (node (lf 16308936883) (lf 94569274638376) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610195) (lf 1130531063107223622) (lf 64327403610195) (lf 64327403610195)) (node (lf 140203907735787) (lf 1062958370958999622) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 963857191810515078) (lf 95662008434734) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515577) (lf 1144009971319963694) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 90169349013516) (lf 53332287348821) (lf 53332287348821)) (lf 69826975162455))) (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 92368640737296) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 123158993305676) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 90170020102166) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11476787339) (lf 3293521) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 11007123492) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621357445551783976) (lf 118759604551736) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 1225023080250851340) (lf 774708756574732316) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 134702591025331) (lf 112161460944936) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007239381) (lf 6789068426640514777096) (lf 134705007239381) (lf 134705007239381)) (lf 9372026984762366017710)) (node (node (lf 1261056275651919880) (lf 116553870237760) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516157) (lf 954862082686713908) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 135249326424076) (lf 1007711) (lf 1007711)) (lf 1144050110474928310))) (node (node (node (lf 11074117765) (lf 3227941) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 7822338300747308433424) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369609413) (lf 131955757547606) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 134150485868566) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 3318163) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812884133) (lf 783713200876404766) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097415308) (lf 16845930564) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 14496235600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 7896017206044386557996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 9127460872) (lf 65426915254343) (lf 65426915254343)) (lf 16175186152)) (node (node (lf 10478164998020038606860) (lf 13691543628) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564827) (lf 131953475846196) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 6051198666989325418510) (lf 1663131) (lf 1663131)) (lf 1139548160517701820))) (node (node (node (lf 4765048839) (lf 3522869) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999399) (lf 6641584557038233780252) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503909063) (lf 1130531058946473992) (lf 15503909063) (lf 15503909063)) (node (lf 15906676933) (lf 118758262374436) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96218744414351) (lf 1144001175226941470) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 16846340214) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 8707746009480191049784) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7822230220957683957892) (lf 92369916002344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 9371900847131911159852) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 7231763265011608305676) (lf 135804250415303) (lf 135804250415303)) (lf 13724936101522781798452)) (node (node (lf 12819095695) (lf 15033720928) (lf 12819095695) (lf 12819095695)) (node (lf 8389107765) (lf 123157516910646) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 118756785979406) (lf 15101304989) (lf 15101304989)) (lf 8523620417)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1144031961552699456) (lf 8523341871) (lf 8523341871)) (node (lf 2089183) (lf 9932767252) (lf 2089183) (lf 2089183))) (node (node (lf 11342520455) (lf 3211591) (lf 11342520455) (lf 11342520455)) (node (lf 8560118005452542083208) (lf 100066027552796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12175328511995280900106) (lf 1130504671472320532) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911047) (lf 108862791794726) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 79169334018064) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 7527082322370501181480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 1130537662727225452) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 1108016358136594512) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 1144009973803499566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543159) (lf 116559910174766) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054346977364) (lf 9002749775282748817420) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 13798700558169410289718))) (node (node (node (lf 4630585349) (lf 3440925) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 94567664025616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 139651667968076) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 91269531746326) (lf 1876163) (lf 1876163))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 9371909845535072895004) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947084) (lf 11141341222) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 134152767569976) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731956873) (lf 85766403784732) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447589) (lf 9371909852132142661672) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 82472499068936) (lf 134704738771093) (lf 134704738771093)) (lf 7584211049)) (node (node (lf 1269787) (lf 131954482479168) (lf 1269787) (lf 1269787)) (node (lf 516147) (lf 7822338320538517733428) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 8707691942095406694412) (lf 1810643) (lf 1810643)) (lf 2072827))) (node (node (node (lf 13221798021) (lf 3211559) (lf 13221798021) (lf 13221798021)) (node (lf 127005338427527) (lf 116557896908816) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377247941) (lf 139652339056726) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 828744800177422358) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3473761) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 7896017198347805163550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845511) (lf 2056272) (lf 16040845511) (lf 16040845511)) (node (lf 62129722466349) (lf 16375513168) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5704687637) (lf 86865915412510) (lf 5704687637) (lf 5704687637)) (node (lf 31339772698647) (lf 963864884029161516) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907527) (lf 130851011411976) (lf 65427317907527) (lf 65427317907527)) (lf 16577896691)) (node (node (lf 12684861581) (lf 1144026466477916236) (lf 12684861581) (lf 12684861581)) (node (lf 2056371) (lf 954863182198341686) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 6051207674188580175886) (lf 6510321741) (lf 6510321741)) (lf 115457101795695841518534718))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 57727112224777) (lf 92369446043676) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564253893) (lf 10403020812) (lf 14564253893) (lf 14564253893)) (node (lf 15369543845) (lf 134151425392676) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 3162487) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458746023) (lf 116558836432926) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271053890756624) (lf 1130531062167699512) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 139104127590573) (lf 972878680488017976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563207) (lf 11275624488) (lf 2080563207) (lf 2080563207)) (node (lf 100617327796375) (lf 131952938975276) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 6789068428839538032652) (lf 118211661586583) (lf 118211661586583)) (lf 134706483601589)) (node (node (lf 10671595665) (lf 1135030264486920288) (lf 10671595665) (lf 10671595665)) (node (lf 12685058221) (lf 139650191573046) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1107963581578215438) (lf 16980353229) (lf 16980353229)) (lf 7584096321)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 6641530507245635469328) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325175) (lf 1135039055815114816) (lf 17114325175) (lf 17114325175)) (node (lf 6510338129) (lf 130851816718356) (lf 6510338129) (lf 6510338129))) (node (node (lf 11342585993) (lf 3342663) (lf 11342585993) (lf 11342585993)) (node (lf 3154485291) (lf 10469507100) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 1130522263658627092) (lf 1925323) (lf 1925323)) (node (lf 15503777959) (lf 129753513033766) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745353871) (lf 10939924496) (lf 11745353871) (lf 11745353871)) (node (lf 31339638464533) (lf 819747495453573160) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 7231754255613330292744) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175194287)) (node (node (lf 3825393673) (lf 1008905279020490804) (lf 3825393673) (lf 3825393673)) (node (lf 3825639465) (lf 123156980039726) (lf 3825639465) (lf 3825639465)) (node (lf 15101272277) (lf 101164465455116) (lf 15101272277) (lf 15101272277)) (lf 140204310323415))) (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952419553314) (lf 9371729694952907980816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 9371954912317672259668) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 101165136543766) (lf 1892547) (lf 1892547))) (node (node (lf 42333143965709) (lf 3424599) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532865973856059428) (lf 138548935098396) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960629957) (lf 1130533259983028262) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461608) (lf 118760409858116) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1543675923) (lf 954852741669879836) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 9298239969427482083368) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 8707538817509052563464) (lf 134704470204565) (lf 134704470204565)) (lf 62129722695761)) (node (node (lf 1286299) (lf 138546787147840) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 7896161325630509187124) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 7969876222341210996748) (lf 1827027) (lf 1827027)) (lf 2072701))) (node (node (node (lf 1543577607) (lf 3375405) (lf 1543577607) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 131951059927056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229559387742274) (lf 139653010145376) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7852564549) (lf 1044917583902015510) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 3178857) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 8855256897381701435422) (lf 1433647) (lf 1433647)) (node (lf 122059348295822) (lf 16846225512) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057873101) (lf 129757942218856) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283283) (lf 13087522846) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 1135001672419377196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 828737103596027912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577880243)) (node (node (lf 1302559) (lf 14227767363) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 1144014369366474806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 90169483231246) (lf 8389369941) (lf 8389369941)) (lf 1148555360443547838))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 92919941079177) (lf 8264916049926136627228) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564253833) (lf 891789696731144204) (lf 14564253833) (lf 14564253833)) (node (lf 7047274567) (lf 7305793448880598712356) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879765196806) (lf 3449251) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1071952929991475342) (lf 9371909846634584522782) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 1130512371275055172) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 1098979471933440056) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322647) (lf 819750793988456494) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 7969660049559096819724) (lf 135804116066455) (lf 135804116066455)) (lf 1135041812513980628)) (node (node (lf 10604478608) (lf 16107044931) (lf 10604478608) (lf 10604478608)) (node (lf 16980091053) (lf 13690830912) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 675621313334919188) (lf 8523620447) (lf 8523620447)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 548869) (lf 548869)) (node (lf 15033663632) (lf 1144046255204073539) (lf 15033663632) (lf 15033663632)) (node (lf 4362592303) (lf 14227767360) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 8560027921910960783380) (lf 15101321431) (lf 15101321431))) (node (node (lf 1140924423) (lf 3547567) (lf 1140924423) (lf 1140924423)) (node (lf 101716168319113) (lf 7527082315773431414812) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638143113) (lf 1130533258238197772) (lf 15638143113) (lf 15638143113)) (node (lf 7986798631) (lf 8560181053094384680996) (lf 7986798631) (lf 7986798631))) (node (node (lf 96216999387271) (lf 3441021) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 138549069316126) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130531062973005892) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 9003083065844430651448) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 1135014320024813612) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 1008901980485582894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 7969669056758351577100) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1135041811574325428))) (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 8264852992934283558928) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592313) (lf 116561923440716) (lf 4362592313) (lf 4362592313)) (node (lf 123709958095064) (lf 8707691946493453205524) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 9597722763) (lf 3178833) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 112160655638556) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 828744803063103510) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040680) (lf 107764488110136) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 44531361898505) (lf 1143993478645571600) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 1008898681950699560) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 9076437670186895654920) (lf 134704470319301) (lf 134704470319301)) (lf 140203773452463)) (node (node (lf 5973155861) (lf 12214362166) (lf 5973155861) (lf 5973155861)) (node (lf 101717040857256) (lf 819754092523339828) (lf 101717040857256) (lf 101717040857256)) (node (lf 1007709) (lf 127552744914956) (lf 1007709) (lf 1007709)) (lf 1144050111280365750))) (node (node (node (lf 11074084997) (lf 3522847) (lf 11074084997) (lf 11074084997)) (node (lf 96218610196615) (lf 100065222246416) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940565910645915652) (lf 123159664394326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 127553416003606) (lf 1990851) (lf 1990851))) (node (node (lf 86321394720907) (lf 3391835) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125925) (lf 774706001621647390) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 12349038648) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 127556637229126) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 810742495222071340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 101164197019656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507124990184)) (node (node (lf 10478020865789331144716) (lf 954875282128011340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056381) (lf 123157382692916) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 8560262104693537964044) (lf 2056403) (lf 2056403)) (lf 1139548161054703836))) (node (node (node (lf 4764852231) (lf 3506479) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 7526983236581629083676) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761479) (lf 10402988040) (lf 1761479) (lf 1761479)) (node (lf 15638241477) (lf 107763145932836) (lf 15638241477) (lf 15638241477))) (node (node (lf 7526974222789667537028) (lf 3342697) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328842320922066958) (lf 1080950779504230430) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192781) (lf 16375832692) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091621) (lf 135255903092846) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954848892909928580) (lf 774711505823563816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 9298077842039919706156) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311441748119) (lf 5460875833932270125068) (lf 119311441748119) (lf 119311441748119)) (lf 68727329169461)) (node (node (lf 10671546511) (lf 1080987066810892384) (lf 10671546511) (lf 10671546511)) (node (lf 8389140541) (lf 8265105215404137693238) (lf 8389140541) (lf 8389140541)) (node (lf 15101305045) (lf 101164599672846) (lf 15101305045) (lf 15101305045)) (lf 8523849793)))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 1080981565829988416) (lf 4228309023) (lf 4228309023)) (node (lf 1827031) (lf 101165002326036) (lf 1827031) (lf 1827031))) (node (node (lf 9740061023700435124228) (lf 3293509) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 828755251310133384) (lf 9371756723147742019612) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127557845958792) (lf 16845488142) (lf 127557845958792) (lf 127557845958792)) (node (lf 15638257863) (lf 9076870031144286797860) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745239183) (lf 3244417) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 95668786282536) (lf 12282388627) (lf 12282388627)) (node (lf 64327672078421) (lf 1130533262130511942) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194347) (lf 1098987168514834502) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870386419851410) (lf 11678277678) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35737953558581) (lf 8265060175009817395246) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401685) (lf 6789140486433576091660) (lf 5973401685) (lf 5973401685)) (lf 69826975162423))) (node (node (node (lf 872488965) (lf 3522841) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 9371702673355143708688) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 9371954907919625748556) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 7231862349700968775702) (lf 1892581) (lf 1892581))) (node (node (lf 13624270987) (lf 3342673) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 9371900838335818137628) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 16845668388) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 127555697705016) (lf 16175145191) (lf 16175145191))) (node (node (lf 1225023080250834952) (lf 810737553593761820) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 99517816152213) (lf 116559507521576) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 666607517010395144) (lf 121510599237781) (lf 121510599237781)) (lf 1974385)) (node (node (lf 1261056277933637652) (lf 123151745310784) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 499763) (lf 963869282075672628) (lf 499763) (lf 499763)) (node (lf 680011) (lf 7231952416195958210572) (lf 680011) (lf 680011)) (lf 9372058511608756486326))) (node (node (node (lf 13221601413) (lf 3309861) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774343) (lf 8855355968876922372112) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758931077) (lf 9298239994716249522262) (lf 13758931077) (lf 13758931077)) (node (lf 7315726437) (lf 135249997512726) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3375457) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739076749) (lf 7895990176750040891422) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681671) (lf 13288824902) (lf 16040681671) (lf 16040681671)) (node (lf 1941613) (lf 15570108496) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 783715955963707422) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 118756383326216) (lf 48934106488855) (lf 48934106488855)) (lf 16175169768)) (node (node (lf 10537312397) (lf 13690830915) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 9298239976024551850036) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 81373390077966) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241161) (lf 756690503600504860) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036103) (lf 1130481581190922252) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 127554355527716) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582788) (lf 3178869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756684) (lf 1130511270958104632) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 139104396091565) (lf 7969885253729721565240) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087519248516) (lf 918826693899681832) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107859607) (lf 117659287601196) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 9076437672385918910476) (lf 119311441649815) (lf 119311441649815)) (lf 13724904574675183108148)) (node (node (lf 14966841503) (lf 15033172035) (lf 14966841503) (lf 14966841503)) (node (lf 4094009373) (lf 9371954895824997842998) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 127552879132686) (lf 14832804045) (lf 14832804045)) (lf 8389533793)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 17047249022) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 15033172032) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 118757188632596) (lf 1826975) (lf 1826975))) (node (node (lf 92918464454789) (lf 3227975) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 954848888547180572) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679563) (lf 882786895388696596) (lf 1679563) (lf 1679563)) (node (lf 16040911015) (lf 11140726822) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 918841536031588368) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 7822230227550390878248) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 5239505895649074839560) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192058031) (lf 9076870068527682142312) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675913) (lf 819754099167117364) (lf 1543675913) (lf 1543675913)) (node (lf 3825655849) (lf 8265105211006091182126) (lf 3825655849) (lf 3825655849)) (node (lf 123709622509781) (lf 9076536751577721241612) (lf 123709622509781) (lf 123709622509781)) (lf 140204310421719))) (node (node (node (lf 1409392645) (lf 3473693) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 9297933711458680799248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 117661971955796) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 6789149499130388987926) (lf 1876131) (lf 1876131))) (node (node (lf 42332338626571) (lf 3539285) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538124849165) (lf 123155772080156) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 16845684774) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388457) (lf 135252279214136) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940489) (lf 918823944650850332) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447573) (lf 123156577386536) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 6789077433839769534472) (lf 134705007206597) (lf 134705007206597)) (lf 62129856913489)) (node (node (lf 237595) (lf 1335360) (lf 237595) (lf 237595)) (node (lf 516139) (lf 8265060178308352278580) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 9002839847275296391180) (lf 1810635) (lf 1810635)) (lf 2089211))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875298439) (lf 8265105194513416765456) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 9372081014206750490710) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 7969822184643240591382) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 98966650126366) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966907023) (lf 14496784472) (lf 14966907023) (lf 14966907023)) (node (lf 68726792233005) (lf 129756868477016) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46732801187861) (lf 1008893184392585246) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 1008900880973955116) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 134149546344456) (lf 65426780905495) (lf 65426780905495)) (lf 16443662547)) (node (node (lf 14832345229) (lf 1144026463994478659) (lf 14832345229) (lf 14832345229)) (node (lf 1400987) (lf 963870381587300406) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 82472901722126) (lf 8389402717) (lf 8389402717)) (lf 140204310388927))) (node (node (node (lf 10134610055) (lf 3473723) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 9371702679952213475356) (lf 57728185999369) (lf 57728185999369)) (node (lf 15637995717) (lf 16845471756) (lf 15637995717) (lf 15637995717)) (node (lf 1892455) (lf 135250937036836) (lf 1892455) (lf 1892455))) (node (node (lf 9961376916589078724614) (lf 3252619) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384938639) (lf 8265105202209998159902) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078755344) (lf 1130533261190987832) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 130307497500845) (lf 1044936275599687736) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691241495) (lf 1144006675268616232) (lf 3691241495) (lf 3691241495)) (node (lf 135801968418983) (lf 138550008840236) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 7231790286609372577804) (lf 135804116164759) (lf 135804116164759)) (lf 139104664461525)) (node (node (lf 15100797085) (lf 1144037459110920259) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 954875276826345536) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 6124994653782087483412) (lf 14832738461) (lf 14832738461)) (lf 1729450434148171840)))) (node (node (node (node (lf 1597575) (lf 3375377) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 7822122127965194256400) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 16912449600) (lf 12819226783) (lf 12819226783)) (node (lf 6510288977) (lf 7305739396888977145876) (lf 6510288977) (lf 6510288977))) (node (node (lf 756683911430455428) (lf 3162443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3020251147) (lf 1134992876326354972) (lf 3020251147) (lf 3020251147)) (node (lf 1663115) (lf 1130533258775068692) (lf 1663115) (lf 1663115)) (node (lf 9076870068535266164902) (lf 130853024677926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6420178585566483398790) (lf 13087408144) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 8264961092519480180776) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 7305541231908302716936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114718443)) (node (node (lf 5972877321) (lf 12080930868) (lf 5972877321) (lf 5972877321)) (node (lf 4362543145) (lf 9371954891426951331886) (lf 4362543145) (lf 4362543145)) (node (lf 123159866687700) (lf 107761535320076) (lf 123159866687700) (lf 123159866687700)) (lf 140204310323383))) (node (node (node (lf 4630683653) (lf 3408159) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 7527082309176361648144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 131955623329876) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 107762206408726) (lf 1892515) (lf 1892515))) (node (node (lf 42334217707533) (lf 3539287) (lf 42334217707533) (lf 42334217707533)) (node (lf 11068532857727317475340) (lf 139648446742556) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 1130534359494672422) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 127556503011396) (lf 7449976939) (lf 7449976939))) (node (node (lf 82814444134824463330082835) (lf 1008892084880957468) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025301) (lf 9372026945722454507560) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 90169080578056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7584194641)) (node (node (lf 1302683) (lf 138551552344128) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 116560312827956) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 8560181039900245147660) (lf 1827019) (lf 1827019)) (lf 8389566573))) (node (node (node (lf 2617319431) (lf 3391789) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 9298239956233342550032) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1468220762288046086) (lf 138554572243056) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7852564517) (lf 1107967979624726550) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093893) (lf 3211625) (lf 112710479093893) (lf 112710479093893)) (node (lf 25841409253391) (lf 100066161770526) (lf 25841409253391) (lf 25841409253391)) (node (lf 130855441318030) (lf 15838961772) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057873069) (lf 130857453863016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 1134993975838007326) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 1144008871808335916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 7969822176946659196936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16309182643)) (node (node (lf 10551816850382935736334) (lf 1144030862041055299) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548349) (lf 8265060179407863906358) (lf 1548349) (lf 1548349)) (node (lf 6241820701) (lf 6789140487533087719438) (lf 6241820701) (lf 6241820701)) (lf 1148555359906676926))) (node (node (node (lf 13355901063) (lf 3408193) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402149) (lf 94568469331996) (lf 128104447402149) (lf 128104447402149)) (node (lf 15637995657) (lf 1130512367516958732) (lf 15637995657) (lf 15637995657)) (node (lf 7047274535) (lf 7969876235535350530084) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 123155906297886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 107757508788251) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 9076770962947600744504) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 100615985488019) (lf 1008900880973979692) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 8264961095818015064110) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571270) (lf 8559955859918876213260) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1135041812513980596)) (node (node (lf 123155906789520) (lf 16107724912) (lf 123155906789520) (lf 123155906789520)) (node (lf 16980091037) (lf 1135019264605519936) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 7969669061156398088212) (lf 6510338079) (lf 6510338079)) (lf 3293443))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 303139) (lf 1144046259834699888) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 1135023662652096576) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 9076536755975767752724) (lf 1843423) (lf 1843423))) (node (node (lf 1140924421) (lf 3178821) (lf 1140924421) (lf 1140924421)) (node (lf 128105521160357) (lf 7822230220953321111580) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557845958852) (lf 1130538755796418572) (lf 127557845958852) (lf 127557845958852)) (node (lf 6912794663) (lf 8560262117887677497380) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956871) (lf 3539325) (lf 9731956871) (lf 9731956871)) (node (lf 12282405043) (lf 139648580960286) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 1130537660042870852) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856929839) (lf 891820483728162884) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 118209782210711) (lf 1144008874291871788) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1080959575597252654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 8559964867118130970636) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023543))) (node (node (node (lf 1597587) (lf 3408153) (lf 1597587) (lf 1597587)) (node (lf 125905424130181) (lf 86871082516496) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575929) (lf 117661435084876) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 9002839851673342902292) (lf 843877) (lf 843877))) (node (node (lf 11476770955) (lf 3211601) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 7896161312436369653788) (lf 11611234443) (lf 11611234443)) (node (lf 51132727140421) (lf 1130511268676403222) (lf 51132727140421) (lf 51132727140421)) (node (lf 1621353597059760168) (lf 108863999754296) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44531361882121) (lf 711654507528044572) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 11274813480) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 5534689829625983565832) (lf 117112149942421) (lf 117112149942421)) (lf 16040911023)) (node (node (lf 5973155849) (lf 1144014371850010678) (lf 5973155849) (lf 5973155849)) (node (lf 12416630952) (lf 7527091336166825705524) (lf 12416630952) (lf 12416630952)) (node (lf 778323) (lf 129751768203276) (lf 778323) (lf 778323)) (lf 1144050111280234678))) (node (node (node (lf 13221568645) (lf 3178789) (lf 13221568645) (lf 13221568645)) (node (lf 127005338443943) (lf 1080943082922835984) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943859833552900) (lf 9298167937122211463254) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 129752439291926) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 3440987) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 7527046288075924013086) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 16845832248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 129755660517446) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 1134992876326379548) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 7527082324569524437036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 107761266884616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 132507124990184)) (node (node (lf 10478164980977407000588) (lf 1008918473160097859) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564851) (lf 9298167918430513791028) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 9076770938758344933388) (lf 1728667) (lf 1728667)) (lf 1139548161054703804))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 57727112241189) (lf 8264852999531353325596) (lf 57727112241189) (lf 57727112241189)) (node (lf 1892551) (lf 16845438984) (lf 1892551) (lf 1892551)) (node (lf 15638241445) (lf 108862657576996) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046280383705464964) (lf 3195245) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852366) (lf 10603724830) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 16846323828) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 135256305746036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087519248530) (lf 783718705078321192) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 116559775957036) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881991) (lf 78074720927756) (lf 122610110881991) (lf 122610110881991)) (lf 64328208916533)) (node (node (lf 12819095703) (lf 1080987063388209219) (lf 12819095703) (lf 12819095703)) (node (lf 4094074925) (lf 8855401025763917086774) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 107761669537806) (lf 15101305037) (lf 15101305037)) (lf 8523751521)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 16913031292) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 14362001472) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 107762072190996) (lf 17114587351) (lf 17114587351))) (node (node (lf 92918464454791) (lf 3342661) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962468516) (lf 819740898383806492) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127557845942408) (lf 10403086356) (lf 127557845942408) (lf 127557845942408)) (node (lf 15638257831) (lf 101166210285606) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 756694357259911184) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 6715425583125804515368) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 1130534362850115672) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192090799) (lf 1099005860212703312) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 11677491246) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 112161863598126) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 7231862344203410636812) (lf 6510288983) (lf 6510288983)) (lf 69826975031351))) (node (node (node (lf 1409359877) (lf 3375389) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 7527046280379342618640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 131955086458956) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 7305649325995941199894) (lf 1925349) (lf 1925349))) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 8633859947400709554314) (lf 8265105201110486532124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1044925283906158628) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 129754720993336) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79724190736521) (lf 810733699330375708) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 9298113868637915480104) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 7969660047360073564168) (lf 134704738771141) (lf 134704738771141)) (lf 62129856946281)) (node (node (lf 1261056277933637640) (lf 131952334995520) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 499755) (lf 12080119860) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 7305739392490930634764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1024123))) (node (node (node (lf 11074183301) (lf 3326245) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 112159850332176) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369674949) (lf 9372026971011221946454) (lf 15369674949) (lf 15369674949)) (node (lf 7852597349) (lf 7231952421693516349462) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (node (lf 846771849111306380) (lf 95668115193886) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624729743) (lf 16845946950) (lf 13624729743) (lf 13624729743)) (node (lf 68727060930637) (lf 15838576720) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3557007381) (lf 819741998096760862) (lf 3557007381) (lf 3557007381)) (node (lf 1499191) (lf 100067101294636) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 127552476479496) (lf 65426915254295) (lf 65426915254295)) (lf 1990771)) (node (node (lf 12684861589) (lf 13691805772) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 138550545711156) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 6789068429939049660430) (lf 1810525) (lf 1810525)) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 7527028272577902870556) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503909063) (lf 1130484879725854732) (lf 15503909063) (lf 15503909063)) (node (lf 16443547845) (lf 129753378816036) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 112160789856286) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256791060496) (lf 101163324801080) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 132507057627309) (lf 9002902921859335503928) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 954855490918711336) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 6051198665889813790732) (lf 135804250415255) (lf 135804250415255)) (lf 139104664576213)) (node (node (lf 105014031999119) (lf 15033983072) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 131953610063926) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 7969822180245194080270) (lf 16980353237) (lf 16980353237)) (lf 8389533761)))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1144052852273938499) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 1144037459110920256) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 127553281785876) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731907717) (lf 3260743) (lf 9731907717) (lf 9731907717)) (node (lf 1044936279962452104) (lf 963856087936139292) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15772262603) (lf 1130511268542185492) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 118758396592166) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 1008895936393117712) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 8264952085320225423400) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 5460866824533992112136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114734831)) (node (node (lf 3825393685) (lf 98966985769012) (lf 3825393685) (lf 3825393685)) (node (lf 35737953542185) (lf 117659421818926) (lf 35737953542185) (lf 35737953542185)) (node (lf 14564384981) (lf 91268860657676) (lf 14564384981) (lf 14564384981)) (lf 140204310421687))) (node (node (node (lf 2483134469) (lf 3490077) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9371909876321398472788) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7231871356900223533078) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 3359063) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 9371954881531346681884) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 91269867634726) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241449) (lf 108864805060676) (lf 15638241449) (lf 15638241449))) (node (node (lf 79724123619464) (lf 918820090991370268) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702859493557) (lf 9371954888128416448552) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 675614716265152520) (lf 121510330671253) (lf 121510330671253)) (lf 7584211025)) (node (node (lf 253979) (lf 548928) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 112162266251316) (lf 1007679) (lf 1007679)) (node (lf 2056413) (lf 7305793435686459179020) (lf 2056413) (lf 2056413)) (lf 2056435))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 6715398561535624495238) (lf 117657408552976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 131956428636256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 8707691947592964833302) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479126669) (lf 3195235) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 819741997895434270) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 16846094424) (lf 16040648847) (lf 16040648847)) (node (lf 110016382146554406048989228) (lf 134154915053656) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 10940039198) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 1080958476085624876) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151174) (lf 135249057988616) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16443662515)) (node (node (lf 121506572181645) (lf 1080980469741125716) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 1008906378532094006) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 6789077437138304417806) (lf 6510321693) (lf 6510321693)) (lf 1148555360443678942))) (node (node (node (lf 11208351879) (lf 3506491) (lf 11208351879) (lf 11208351879)) (node (lf 10920940896786378440712) (lf 7527046286976412385308) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13356277897) (lf 1130504670935449612) (lf 13356277897) (lf 13356277897)) (node (lf 7449944167) (lf 7231952429390097743908) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448974183116652550) (lf 3277175) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 855780147877691534) (lf 8855401012569777553438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 1130537659237564472) (lf 1728595) (lf 1728595)) (node (lf 139104127393965) (lf 1062950674377605176) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838725143) (lf 94568939257900) (lf 5838725143) (lf 5838725143)) (node (lf 105015642742935) (lf 139649520484396) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068487) (lf 7305577262904345001996) (lf 135804653068487) (lf 135804653068487)) (lf 139104664461493)) (node (node (lf 15100797073) (lf 1144037463741677664) (lf 15100797073) (lf 15100797073)) (node (lf 16980091061) (lf 963882476215304256) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 82473304375316) (lf 16980353181) (lf 16980353181)) (lf 3162371)))) (node (node (node (node (lf 1204363) (lf 3408145) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 85771570872336) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 17046683712) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738600517712) (lf 828743700665794580) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3244363) (lf 1138699) (lf 1138699)) (node (lf 7181017131) (lf 1144000075715313692) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 10403102742) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 134151559610406) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 1134986279256612880) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 100066832859176) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 9076428662987640897544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140203773485231)) (node (node (lf 5973155863) (lf 100066497396790) (lf 5973155863) (lf 5973155863)) (node (lf 101717107974313) (lf 131953073193006) (lf 101717107974313) (lf 101717107974313)) (node (lf 778333) (lf 108861046964236) (lf 778333) (lf 778333)) (lf 140204310192311))) (node (node (node (lf 4630814725) (lf 3440927) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 7822230214356251344912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565911115702338) (lf 9372026969911710318676) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990891) (lf 108861718052886) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3211609) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068532865973856059404) (lf 9372080982320913285148) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 1130537658029604902) (lf 130305886822541) (lf 130305886822541)) (node (lf 7181262891) (lf 129755526299716) (lf 7181262891) (lf 7181262891))) (node (node (lf 10134659219) (lf 1080949679992627228) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 138549740404776) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 6789140484234552836104) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7584161873)) (node (node (lf 1269907) (lf 139648916504640) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 9298113875234985246772) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 972854491232206860) (lf 2056415) (lf 2056415)) (lf 114852565098911132447113276))) (node (node (node (lf 4764803079) (lf 3457325) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 138548129792016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1468229558381068294) (lf 139654083887216) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 6778560549) (lf 91270471270436) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3228009) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049777679) (lf 918821190502973470) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 16846258284) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104127639757) (lf 130857722298476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670533) (lf 1144003926154002462) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855638) (lf 7822338316140471222316) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 8707691939896383438856) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9224480056519836713138)) (node (node (lf 10551960965571011592206) (lf 14362632278) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 112162400469046) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 7231862345302922264590) (lf 8389369933) (lf 8389369933)) (lf 9408965512754617893054))) (node (node (node (lf 13356032135) (lf 3440961) (lf 13356032135) (lf 13356032135)) (node (lf 101716168335497) (lf 9297933718055750565916) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638143173) (lf 972854491231772684) (lf 15638143173) (lf 15638143173)) (node (lf 7449927751) (lf 8560172045895129923620) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 131951999451166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 107762542051396) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 8707908139066776682552) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118208171532435) (lf 1080971124496269356) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 9371765740242601426990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 6051207673089068548108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1135041812513849524)) (node (node (lf 15033680028) (lf 1135039055815114819) (lf 15033680028) (lf 15033680028)) (node (lf 1135011022027194524) (lf 963886874261880896) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 8523604055) (lf 8707538824106122330132) (lf 8523604055) (lf 8523604055)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p32967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf41d4509986e20e9a194c33506520f6a84bd06120ba3fd61048ff4a12b073407250938cca1aea848c5490f4d423e0e681faa08718ec31e802886b310b41ac904320d6417682e8898a11b12f425b85cca11715c42e6508983ca0632843c60d0b9942160e6804901c916162c28856a107017c83050818eae0f6a83fc37506f20f6a83ec6271fb9235e47f88d70c552236106825c8fff1ffc44648f391fa23ca83dc8931fe13fd63428ff4a0f31b0437e507786de097283ac42b006611122bcc5790b9941ce418883ca0e30ab41ed506f80664142836c2090d0a0d6411f506b84121a1c11f4fad8d1e3eb2834c6831fb9419e48188cf0c3d419621682090d0e08fc230834f0a921ea2831c1cd00921f72830c42d0d06152c230505f9eae224a82ec8cb10a9416e80988868ad318fc39545658ad215942e650598d4e415e22f90559fa2236a829c63f0ef54146215865b0a1e11122c2c8791136117a22ec42d08b9160e2c185bb0b09413e27d8580a09b1d4c3378648a0971444222504988ca1672823c049039a3ffa822c3590699410e341855508c1203e0f48ef8870f232c4074385870a0f1c1c35041808204bc8054fc7840e3f1a81fc77b06161c0a1a6c209069940f6104835504d608fc7f086a8903723d440d503b802200340c45039801a062a1a6c67d00ce08fa1a4c34d077e0d2281bc60d206b11942be4f5580fe3d52819c6130e2e1f5a7b0c41f1ec140c62db85b108361f6a0c8c041013a005c073418d832200640c6502f872e40b61ce8baea057125426d4785827e058a3bfc76515551c0e3c286310efd1bfe381862f0dfd217e475885ea053138426c80ad0239409e33d86a6a04b0a6c17350238ce608d2810c37d06e20a3a80fc5270b994076360872a86d70294071436586d60d941ed425f8832107412f501b882e0dfa80cc64700513be609f818a9deb18b4317872a8e5f3bd477c872f1ded405e28285cca02b21e4472501391fa224422f4217840e00dc15b8216a02304fc0b4500f8d821c02806c0a50239402e05280e68f571d4c3c047a78f4e18e43d550099d9e3b443978ecca00f0834802c69904bd400e21985e50bce115a437c8fb10dd40063da83da9fff02940724ffd838206ec0724ffb89fa1d7a7fcc8ef11251da63b488dd11df23fc4774ff7841e0a9c0144fdd80be3f727fac355047d3fce00d86489fe31a1c22fc42d08bd3fbe216806b08c13fb602881649fd7083434a86489fd33cbc4044fe7828e15942834fe58c0e136a7f1c27f0d2a01c412d4849811a212447f880a9fc33cbc46d48ab919622aa7efcfd111493f76216845f1fb7023444888fd1011241648288b391f622ca7ecc11d09b53f5e32487b70eb217327eac6890d75110e21584429fa700dc01f8d7488b710b422d4fd191fa22427e7c5b90b96130a7e6c207042d3f263db8fc89f9710ac32884429f931d542e64fc78636194c01d82189f8b19443534fc38ef21f223eec13f02c903b630b84210fb903a6074800f01d93f06273812a9f7f17b422484c29f7b1ed4307879f0fb53eee0db840d02ea07827dcc7750ede19227dbc601036e05dc0ef8fb58ab63ece401883e8f9717cc3e54fb189361ee4309871d0fba0f24365416d8f661f243e587530cd219220b3c167002205b23fdc20b008a19c419d828504651fe600587fb0ff120a647d88289f5f107c3ef4fad841a0db4140825c9f57194c10b4fa988361f627d3c5330b3914d629285350b993e9605582eb02393e8e3c986290d4d3dfe10185eb03f5002600480011efd3e8618783da9f3f17b42634f9d860e0e027cdc1e5023a007c0c54f9987ee0fec11a4f9788f21d2a7cacf1f154a02f453e4f93827e063a3efc7b50fbd3e46219820b00a600a27c7c4fb0b993e3633584bb08ad23c62f685cc8fff1ffc4784f8b9f0a23727c4c8cb11193e1e0f28189003e04727c2c8ff10913e0e3a987a89f0305041ed484f827e013c1a081689003200442740b1838202c27bfc6510d4e3d2c22248c191d22302772c6770cf23b927bec5e71ef712542614f69803e064a41dcf6910753de63da87dc9eef1a6412e4f758e523db27b9c20d04bd3dc60a281889edf04fc0c44f6d892a137a7b5c11b05f93da648588cc9ecf057c0ac80289ecb0a9417e4f638bda14fa7b0c7b50c261ca43ee4f5f841a1a6c12f481591ea2052435c5e70985201e403886a921b23d44864f5d8bd23d6e1fb8f598f661f2a7abc8ff11113d5634d825c916f242c45b4f539062233a42ec90310b922ee35c848e9007200c45d4f51911a232c42648bf911223fc45f4f4f90d223ec41947d98f6a1f627a6c0090002194422186a71e97222447f88dc9e931b0437d4f47854a0be2294c5290b993d16107821107b53d0e15282d49e63100c7984805900a20840954f4190fa20c648188309e7f08741f982ce9e7b0c9443e88679206219a79dc4370872173279cc4f90ab53cde1838f35854a0fcc1ed4f33836a178c0e44f31860a0d7a797c8fd10a1220e403888290c723ac431486192162182796c13f00513cae27d85409203240c4804f2990f63c9e485883a90872354421490992162422792c1b50172072c791c12b1e4320c4481881e9e3f3c7c5b180bb14653c7e05c80bf149d3c760da85d707c6072278dc1b70bfa101c0f04f19892e130278bc49b09b1) (ReplayFast.packedGroup 6 0x24c04c826108f611dc8a18dd31bb237846ef867d0ca243ac6e5813f1f260d3c1cf823f02d21424004514384c2397c7358e650cfa018c32890eb047e0d3c7158f931c01450639f8e68a27f0734058505588be1cd482a513d9fa23fc289dc5e7098144d639f861d226a13ca89cc71b0e9143a607b90e9088138be7178e2d1afe019405084ab220b441407b505b9cda399482d8d8a82b7056c0a551378c9e1a9a7f1c0391fc544d644f88df0d5144ce32d8444a2631874277512f8e7e1a82896c64f0e7e1a92895cff11fa2236c894c73f0d51449e73581991c01449639f8e6ca24739ac2a78e74a243185420c81f0a23f0ef41c4511d8e36137288dc30706890d4e1a9904ca2331a2c85c5117841a1a544468029222b0c340a54f259e4a398a889c0390cf63f8c82f8462a0b700e47f1867b20b51aae44f888a8d531aac31386a8a22335fc2a68d90a21f19ac877510d8622052a885c7a90f461064884c61703e1441e3048624a1e712640584d89879e0e2240cc065220236247bb868f04b60b6c07d881910363d5c44a845f0c4e1a0c7408d951cc312ac2214d8980ca362473090f3014203d4882c81910363d5c44a90b5a16a110a880c06522023fc2881c1231b15440644a881b01ea43fe0508d8aa1e736242558e60a1bf3d2c83250b3a0ca194401e88dd1eae1112407c13f101e00a424e84dea0cb1944352505d9fbe13ca826cff1207b41748114fe389563f2a798cf311fe13f0e01a87f89f570df47d187290f4d38160d28e049f3706947004f878b76170c26d40c5818a00a2798c89b10ae08f2792ce6d121709ac72f49038d2a096a47ec5b111f923fe303902a91fb16d426d48fb80d6419247bcf3b21bd23d633e903c91d70fb479248e980923f8a46cc0751f0d232e03a8f9a919301ec87948c7886641321acc06b06b1231603590b29187081c7d548858f663f0a0e4c1b5039107760db81dc83c706dc0f147bf8f5e1efa10dc207043508661038218839706d40e541c5836a07120e3c1b5038d10fe215843e888310ac22044478856111a43cc38d1e6107860db81e083bf06dc0ef42418412090211ec209047908ee104823a8fa71ec43e94463885a118a422c885108920e64428838905b2214416481190f220423fec8cb0ff922664658898914723ac451485991d62162410c8eb104104f647d813c90d323ec4344873920621ca3fbc9030fed228648188a090eb242c43a486d921621b2454c8e911ed124e47a8492913f23d4454481391fe204a411c8fd1045002e47e800a8c57236431545af919216ba44ec8c70b5d21d646185ae90e723142d74493913e124a411c89d09250eee43a83ba8fef21cc1dd413d904604f2005c7f700151ff63fe800aa0d701bc852502380d641aa12fc20d04bd3fee10590228cb31edc7fd42178cb2085a7f3c4391fcd40ce3da90329fe301ac7f84fd380763f4a3e5c7b30f953f1e1388fc69f33082c7cc4f8d88663e327d2c0771f49052e0df814a8ebf1edc3af42af841e0aba3ebc7b50fad1f6e3da87da84b7083412d4259841a09620ecc1bb03b108d610582348467082c119422f841608ba118c20b0461095e106825688af10cc22b46cb8f721b2a3e4c7b30f911f1e3d987c68f8b1ecc3e2431384220c4a283c4390a0d08b6105822c83e306f40f847cd8f661f327bbc07b1eed433630990cc9f5b01ec7d64fbd88363ef2076c7b501d93d7e03f8f5ea1fb0f3c1e48380a1f713ec2be453983a214e43ee50e9902e221a16cc27f1ea908fe33e820921d208fa169c2d307820b6287cc71b0e8d43de05080f6a17f1c6c3a5504b807a412a7f1c1cd02c6007c0714f378cf243a482248d583b6080a1bdc37b1123079c0c44851841219ec216902711b623f44288891217e08fa43bc4171e6d20de41b83bb11aa21da12ec27f00e208347f1869505da0bcc12e50f3827e43ca87ac07104fe41da42bc87910ad428e13590a2a1e70df40c750f18932131a12ec25d06c30d841ed50ef892a131a876c6c11e2d161633d8584a1d700f47e28f4b209543a67f086a69eef08341be8f76a0ab415435250e78b86161a872c1d301d5438e106836f0d320962870c49509b141de10690769163240c458504b885619448254f419e8210a2230c42d08c1437e7e485cd028e141a80fc537203d239633c88e4888b10ac22250dd899a173286dc209047d428e104867d214543661fb83daa00b04840464fa380f608341be900491f319ec22f48e591ca23e47d150d7839a058a7aac20d1ea943560898028a1a7179431244618a9a11827aac36d1ea9419e83388b0a1a319ec82b50cf8c9e409a83bc69920ed405640890150d4943363948faea1171c5c3a445778aee422a291c5230b99432e26a85cc91cf23fc47344e1892a173226ec4dd0b7a1382864c65b0a2a1db2863c0f7102f23f440b50c583ca062a861c6131e7521c6485887107752d963de8b64a1830fcc1a550bf82f2118285ecf7f040642ee3038624a1731d4c3d150b78cc21b043a086fca16b189c22f50b386a641aa858c20d1ea9151e021809c8a87150c2d98546a157028485550af8c521e4a84bc06b212d42ae8559060a15b117c855c0f72153206c44a507b8d161aea444c88911fe01ac83d50a784c2429602081350139428e1a9823ea143170c2be509f8ade42761b8818ca137)) (q (ReplayFast.packedGroup 6 0x106c3ed50e98c7e18bc3c05005805a01648024f5584f23d5280ac02d0cee049c39a8567a02a02322b0c5670ac21732740c049039a418c3c28509062a3a0422242df85be132a82ac67720a9404e80988469cef09f473b50cb899e432a86fc1cd02620daa869c2870cce197619c8232863b0c7432e50c78cbe110a32ec65d0431398632f8e60a16b19fc01681271fb942b624b86caa1570c1c1c14fe98d02017409282df011a3fa411e50a98d36096a853c6190409421e24f905f88be417c221505b88863d2c3524fab916622727cdc67104653a3606c84c49d17199c1184e8989f6421a741c5ed21dd39fe01f865f1cfe0c6c740c88f1002086273fc511088939f689e88469cf3197c7e68f51088939de34786671c63223412d823310ee08c2717c673046538b61e482d49c0f19cc1184e058c1a15f26cac0450139364e097809c9b1f0db47af88192161132e33e826d0479131626285b5099535fe17a8d6f8d2a3dca657c2f512052066121811b031914b686f8fe28a5314143ad814a8a4714b42914461862a059a0b8c65106a63f8a07cc06908c103de0ed81fe80c3376c0b880711cd2018414190a5220605c4030828300e24294347825b05b6120c23e84851cd238b403280f90a5203dc6c880a1095600e488240f780e20a0c347825b05b642942948065103244446bf845d112622547ab881b01ee06640018d6f20a2364c0cf909b1b19206603280a1007203dc717881b0a9a225422e452980ca381465790a908b903e671680651cd205c4030828300e24294347825b05b6120c2428fad1eee03e46c88e8901421a0c85640f980ca363c2948ef903b603e440c881b007222548308d948a5314a46c681a51add14a603280a1007203dc294881b0a2222548308e069b1f01946c790ab1d0138b6030847d1ccd381673e854d1c59380e1638dcb8d8a3a12294c0a1095643a2030ce6902e201c403085290902372c7364dd9807212ac27888a7114a3d5c7e890b49b970194732905b214e4252294c06100ca39a422c817100e2121c0238529023e39b433d845f1fa2236c04e8261225114a6736806108b2121c032817100e219ec22f8895103639ac6e586950a52026c09a825b05b643fc07b452982e239a402380710a5202726e5c45909b932c639a8e70902f0c1c1a140fb8d32096a030c06108f6399a030ce671cd205c407d827f00e24294881869b1eaa096c16d806102e201c413f84771cd2429440b40619bb23a0c6c88e3101423f8c03090c7110d205e88188171cd903ee7338e6b08ee03ec08f81351cda205c7344caf9c5a363c03090f6902f39946c58fe30956222c44f913081f703ec40b48ef855a192240bc17100e2151c7cd8e62901f16ec2e184de81f7026c04c817100e211dc73580fb224d14e612f8f368a53098489a40fb84c210d41068e6901f6440c7368e65195a32ac3288539099a134c7d58e750cf243ac7e28e0111ba04fc29481cd20c623bc73981630a121d4418a876c8a73203c7388e010cee43aa07dc2610d3610d473480fb099a134c89a8cb1195e39e473f8e050a523a2c2878a5714a6163c8698a588a5314e429488f681f7083440791611cd2380c7b9818f031a0b6c20e82fd003e076c0f482a509be12540738e651b96221c40b80f981f6001c07c4e0384c20df47018e770cee19e47464e77a1d63802701ce77034a380a8b1d04b0ca20d4a8b0ce051cf1457e7ef845ea28717042e584daa20314ec22b50958cf6194482c4fc38c6e1be279bc61503e13a1e3648e85814e0aba741ce871d0a12147414e8788f611f47434a559fc612ac8a743539e961a820b8cddb1cbe3cdc241848522be39a47f888931eae0d4c7e18e6b1cca38ac0b8811f220606640cf8041214a380473180170032073484a816302ca127c19e85091ce6196c21f4171a2be39a41a98fc31c563cdc2428e6b0a9a120c732845902e204d452a41719fe2224c1048065085a44046c580a1007205c43fc51279c56067c7314f37a2be39a47f88fd111b61a1c1a98e6d1f8638ac79b811f220601048528017228639b422c8e690b12121c2c48e7b1cde12fc84a91269e6f457c7348ff11cda3f4446d86871e6e450e73584812286399279bd15f1cd239b422c83531f8638ac2c48487008e15347f88fd111b6225c46086871cf639bc335861d229a164c24f8f369f873fc4449820900ca10b4037906b220644046c581db01423be40c58e0102723f0a8afce5f1cd20d4c733847d00e611dc8528e6d1cca362c33e915d9cda3f8c7ab88dd2285456e0ed91598c3207fa8abc53d02d1455634486610e821aea8a9c6610d7545462548fcaa29f1aac2784dd9a29e11ec6ec514f9d0611dc73e514d9fe23f7c277514b8cc641ea8a4c5e70c49451e24a84c0a28b106c1ed51438ca244ba895c06f013929562c488fd0c3a42ec52a50a38bd21f127c1c8fd21753cde28484569cf7193439d86a09bc3019c8514dcba096372a6efc33d0a79372e7f18d6e86a709840498dcb090a11f41458e5f1cce39ac7318353209a38ac1a7818f027e3e6a6e5cdcb1cd9374e7bf86250405372e7348dd31b9537662408e7a9ba709846e9826108f611dc6ed8e5f00c219f47358e650ca23f1479b823f11c239d41a788c10d2e3e0c739850f0c3a05e42c94dcb9cd20a3c1308dcb1ba7397c8958e669b97) (ReplayFast.packedGroup 6 0x3324639800719a2049c23c8ccd00be2b1e563915519c12b1e39b8dd894972454525848519a929de31b8700949733240228cab0cbe010c64783c307aa0b3c63981bb0b72171c2c485110a7e33447e784ab14ee2a8405c8097149528f648a80070cc2172c1ea83c30b7228f43a086c1158e319402282cf16252b1e51e80070cc21b043a08ac7122a020c66a8cc918e616e42e38cd11f9e12ac91a86fd191e015429f821f0a222ca251ecac719aa24546648c73147a31946689231246b049c01581bd009e32ac730888f102202340d3819d00ba330c919cc9f22fe32ca918c1a3191d28f648a8cc9158e33540218c8f0a22171c2dc853f008a31cc6688fcf095628f45944ac7922a001c63983d507862b1c021804f18ca0b3c9188b6519c148c633085cb0b721d043608b1389861bf2563c915199200ac003866118e606ec6478ac70e821b0423c8485199a33447e78c6500aa017c09384ab0dfa0234114821f10162c4c5378f5702aa1102563cc7319c22b1c0228c6516cb334485a847919992b1e48a848500a928f66558c8f07aa0f0c1e583d1038206f404a828305160be46618343023a0c6c64581231479245623f8ac690972f3c223c7e517a1085e0df81bd0315001e48a84471992014c0238cab18ca2b1c003827308fe3362003c91519ba31cc2238cc900a632ac15b804718ca00ac10b884b109a20541c38cd1095a049c061800701192d7e0ca8c9e958f0144647804716be3192223cc7319ba245422382b7195601140278c65191e2b1c5afc1a319a92b1e0278c8f008a31940df81bb037a065464f818b0b3207fa223c5b90b9610ec2648c7319ba12bc48a83c307aa0b542238045009e31946478ac7168f06846614ac7958e323c19d9231168d2b1e647843b0b72171c672854516bd111e2dc85cb087613246398cdd095e195c48a802b07860f5416a8cab14ee319402a8ac7088e0cf43e68b6519c92b1e6328cab095e195c661826f042e21347c48442888f12bc0de8ac70cae06ec0b38509088e223c400821704ca32cc8bf8c9f02ee06745b0859719a929de65581bb14ee00ac0218c8f029e06ec10d884d1f12111c0a88a76a29f453c22152318376053c53b4b5f8a2a2d7a917c36d207548b608f81faa44f1a3c12d49398d1e1d1a48ac3c307aa0b542e585b919ba31cc48a84c719560adc91684ad19a124566398cdd07860f5416a85cb037e06ec2dc81c104163e449178029099233241308435095e195c01c8ccd12f624e405c89150886026c4478c651022489a917c1bf038208c41058633005148b60df81c112f225ec014522b88ee11d4148522981360a42913c05f0119077e0bb81de910b17bc1fb88849c631a6c03f8e30a44b02fc0e552238db61b9c32452218cd619a429e511d88ca046c88e521f90de21fa90ec7b90d8f1b1c2e6521b841e083417b52198bae46620bfc17f030a00a290bc4fb0b2e14fa90ac24b0521484e1a084a0a4230aac17e520f886610dc260520d8dca1b64324520b8ee21ddc32452098bf217ec60952078c7218b43c042c181ba076215ec2c1075e0af2902c0ef09c5439e30690e709c5480e1f680b9039548062fd85fd15d547fe12182faa3fb041c23884dc920b176c3b287bf120a47da8fdc56109b547e61fe87c8a3ef13e42c6851aa39f17dc8e7503fa07e0d0a8fac3e123a11286338823485ff16b4250851885f70bfc1e482faa3e7043438d82fca3e31bac26051ef8e3247a28f6c41b0f5147ae30491e9883e3de28f3ceb32316398a8f2c69904b1478e281814aa3c311c481551df80ee095a8eed0b109b9476e24e80b0a3b319b411851738cd245cc37e45698c7215a28ebc7590a0d45fe1b6807b1edd21963ad917e845f19b41174843908621928eac22f23a719c433687cca3a30a6c15f51cf87fa3d628e5c85d10ce472a1d9c3b30649473638d810d09bd472e15f83b9064941e63349078a393127408080b0846f08dc3c383848dbb1ba436e8648a36317a41fd860908363d643ed8f790dc246c28dac3fb2369470e06891c2a38f0a940868729083e0bf28e2c21d0685470e0638028a383087414651bf860e0d1a8dec5bd098d46ee2e184c6a3730fec8dbc5e90f9146d62f491a0a3671a5412c51b18d2205b28d7c30d09fe052a8d6c2651d3146ae41c88b4a3530b3c3368232a34f08741a251a589f615fa8d1c46f0c910d7611c835ca3431bb47ac519f8dde036416a519d8d221e8a8cdcfc90f0146660a781c8a32f0f3c16851958b5212ca8c9c5210b994636182887089634634258519182120bf28c7c68f04b146364518834a31719c411751899062209a8c3c2cf05521be2116c04f0459461612182f69f8302f407981e31f82460e4108840a30301141184f2d80ea3cb211ec687047943663c0877b060e43628bfc141062545c68b88234a2fb44141ed4d7f80ee35fa8bdc3f902d50eee33e805d0996436c182840b05ce218c1dd516d89d245b28bcc6090fb544ce28a9132995f01dc6575177862a08628bac67d1f8945ce31f8780a2e303840b3516f809608c28b6c889088545ae42a83870119434e02790d2a2d31d5c18951678c261f6a718c67300a638c28b2c25b10ee22328b0c07b06da223289ac04f0ce20d0411951318ce6014c22b51298cf600c43298566a2230abc1ed51058d920aba87fc61321ef))) (q (q (ReplayFast.packedGroup 6 0x32cc6458cd918e6327c668867d005a3fa48028ce1101620241c386c10d263d5c79788e31fc641146648ce9118e44b467243bb99ba0984730924d18c64944924800700fe0984730924d24a249240038c6300ee0eea928ccd904e632aa1ddd24d0b9617041dd84e2a49b2d7c63243bb9cc209846318695249a45847308261193e33641398cab0cda4924003800d07760654647524d99b209d46614e6191da09842e585c122aa3982924c04b249121461e585c122aa3de46748fad193e1a3c33085c10b8e21443a08ce1016e11e466a85810a9e4932927ccb319560994632524d8fa2314a925c68f10a143263ff90c8a49319b41668230a48f024491e5245825e001a5afcb5f248700340208006a4830f0c2dc86ff0dfa19a43e4523f837e0704320864300512d7e5af8261013a48f609a800696bf172c2e08b5ea477172c2e0800716bf01b45af52398086059291bc1bf0382083403f8028a46b0b44919484990923f32919c5cb037616e40e080e901c60134260522f81de136a909c07b06da095a894c60303c542a63558442a087193413686a4a03329647edca610fd629227e3c07f21513e4643e84289f13217c4404f1f9e3e287a7a6c1bb1bbf06f40fd4c63996609b466c4b5f80e6136a5a4c107026d2ca6252887488c3001c63984611916048c668446180da11846324b13886a1362482c15312092b4638d82f8950f0f541e581c1037a047426b82f894df116405b4a4b821a04da48ac68f0d7523b62dc85c10c4a06ec0de81fe91cb0b3c37f485185021aea1e8c04f24250c7602f8fdb210508fe31f87008367017c89440b78b96170426c405b8d823faa003c00700b6330c821891519b2001c02d8cc318e60f541e181b3041608341678cab19660a3c01b865304e219f405b86a712ca237446d80bf1eae292c2218ccd08ee33220d9c91519b2001c02d8cc3036616240df81c1005208ee2198435090d06ce0238045008633246558c8f04e239fa05bc1bb041624a41338caa80b7001c48a8cd9037e06f405b818b03120d3c1b68371196633a40d9831d064208fc103805d11ba31947ab805a8367171c2c485c10afa10d4674867d0a9206fc0e081bd0052082c655865304ce08fc472805d00c6215c6328c8b04760b6c099811c816f001c0df81c1193e02dc0d9843307a200a41068cb2836716240d987ab837e06ec2dc85c702ca377c0b143d1993e019c48a8cd9000e06fc0e08f911956194c133819d18ca11dc4288ccc816f02dc003431d84ce09b4655804518c902de64f80b7008606ce0cc8c8e816f327c0ce8c6480b7011c0218cc92096323a003c91519b231cc0de81b3000e016c666867b016e31940238045199232ac1388267198632cc66890f51fc648bc6748887193e3f44034855508c502de139827504da32ac6618cb3009e323c0de922f16bd016e00381b3122a336405b8c6504e6016c655804f191d02de23d8cd480b709cc13a826d1956330c6598f5516bd001e48a8cd903660c840158c730b9606ec2dc8007008e01140218cc91956323c66884c31fc612ac44788010432053c04c8a6e800f245466c81b30642001c0158cd518e6319402d83d1016e0c7466143d188c20232190c6510ca633240298caa863b202c7c28f5700560c7467488ed064233241e8804f191e44cc672875306761e021e8c02b037632ac1e88054864300ac02980511956323c10c831506421eac67248ed9f0a3d5c0158509088a33240298cab2472086218ec38711c6081e33c86a682e708a416740b790163e147ab80b719923f8c66840b780a601446558fc7191d016e0df81bd00be017402d8ccd1966327c239856d03260df46648cd119d212ac33c8f4c800f06cc015891519b231cc00383d5078606f4325862d0cd619b43348cc9059e32ac67280b702e6319402a82070a121114447881110020c746618461011a017402d923288c3049c6684207995606ec103884d07a3118410c42079f122c4a0b9cce5195633241e181bb0b720f442e38043191e15141a5851506422c545438b49012a02e451f40b79956081c664842b19ca00ac1e181bb0b720f442e381bd04c209c4139826719863194659804321ea45846478545069633a464f851506421d4409d8a8716922b4486480b702e6002c47641b3836633521ddc26104ea09cc661865d19550ad60df81c10c8a40620d9c91519b2318c639800707aa06fc0d983c30382334459480290416083431a8643059e32ac65980370ca619f41339235246e1a9446e88db11c63e1479783871f9a086415a82b3090211cc6328ccd216a40141dd52398a6214bc647832119c948de48a8cd90e7e334291accd118e6172c2dc8cc9098614b439686fc9653334448a8cd918e610cc21a8cc9199a122c39f8fe31eae2374445889f0cf612ac8328261013a047c27849158b9606fc2dc81c1122a2ca4014843319a2130c6398433199212ac4e75043834e3192594cb2919aa0f0c1ea820b059e190c00386610b9617042dc847f09861bf43a08e6188f21362594ccd10b1217042dc86250c3a27aa589ce6119a1292e1068cb300d61a1c1058cab037e06f47978fd101f241842318c9f19d215240c98371069e330c1319022947b06fc0e09042922b24546648a3d18e633447e784ab19a233542e085b90c4a18746154a3d9496319451e8261122a) (ReplayFast.packedGroup 6 0x4f2485c2711215124e2178492904710bc411506f87da3f32834c6071ed9411e303914896cb0fc45b250458bce43ba80dc03f218d08f6035823ca02700f4899500780de3be2670c61519c1286e3368a1a90a30cc4428484d8cde21327fdc435246d381e0298e069fe717dc8fc4fe980a63fea7e6c5e124493ed62f08f4124493d460af81d89e63176c0a883f103913a06121901a99d3182487b4ce587c210a251ec5e11479338620e811b03e13366765819d1c81333688784c2999305d478d47198e3203b2661c187224132ce7da81e099530f241de82d0993f137c2da8624991f18040bb81e09917105c8c24c898c2e10843ed4c738e2e03b2632c3cf077e08741684c6387e6465c1a24b658bc6072a5a3c17503b92b1e03b9006950f1bdc3e54a6f8c32080a51ec0bb039528a620f87190fb12886210910886a30ee4201842906a20b8250dc04b059a08d225ac4b50976173247dc131208d21460a091688997017426543538ca20d4c837484d80a24402406c5ed092a3a222e3cddb1bc60994691446182ee05e456e40b7837e070405b42b58ad61e9a02bcf571f9500ae0158c6500ae0ad40369244856b015c91e80732285015e9218cdd056a015c00342b5a4860ad41dd8cdd0b82171c039809300de15fc406846100af3ff425f8056901b06f45108a2902ee327a02bccdd109a015a190c65f06410ad615a8481248620349238850909b06ec0e0884c90a333740dd81c12476213616680e2901b48ec09a80568f5701ac4264321807e214202bccab199200fc02b42b58056319210bc03f0cbe3f3206fc01d1fe5015e1dd8cdd0376070407280e3093e0ac41668cab0cbe2142015ccd10056037c666805707760c8423f8cc90066085c345880d1479085e3d58057064211fc664803301be172c2e08217056a136400d801d19ba19841dd83c30b721b043a0864902da1d4c37c86fb19ca127c15882cd0cb632ac428c4431ea23f3215ac0570642085c3d5847f199200cc01580df199a017c1dd85cb0b820ad4428808d10123cbc7e888fb1966136c1dd80df199a214450d8ce10cfe493250dc1c1037a0bd4098811c90a33344666805f0b9617040de811f024a322c80684d905b60bd44268cb2842f037c2e585c109b20eec06f8ccd00be0c84668805708fe3324019880d042e33a434187ab1fba06f408f812519160bd4806421799d21a0c0df81bd19660d6464f82170a92118c0c4889b069e215c811480d99d220340928c8b00ee01d46598359193d20368348ce88f57015c190847f199200cc6688cdd01be333402f86610776172c1ea83c30b72001c2308c730986007400d808d16ca12ac405880919c23d5c79786c10d1242dc2218649158e0b3c32d828704fa33946618cb30ea63fd4674432199a2337406f8ccd00be015c330808307760f0c2dc8cd5091210cc190800708c231cc00d802d216a023418e8ce1101a33a436087410d12227c0b6861d0df2127c277432199ba00ac06f8ccd00be0eec0dd81c1210e12fc0758ffd05620b3408f8cab011a202c7c2907d1f99037e02b80df08f2335206fc0df00fa0c8206fc4350056015c1dd8cdd037e07040038029210e11d423c8cd501be0c860ce8c9e81bf3354664820b1956197c00380df198639fc7408c8e81bf33543d59230805700340038049191e015c66e802b10a22d1a015ca1b199a0034003802b00ae0eec66e8cb319a2037c6708fe90642322a06fc68d001a001c1ea83cb01be135c17b4a1b801a001c0248c8f19ba015c1dd805f0342330c4288cb314de1a2406f82db10992146140907710a1243e2e083cb1ef121363438f30864304c454340df8026005433083c30b721b043a0872b208a1be406f86fa8427054c0a88a1a80af015c66c40b78416012c014405799a2318c05b901300ae0134426804b00920eec6558cc90642323c1098c8b00b2023440588c39eae3e149208444842704c41dd8cdd0376084a426c3bb19ba06ec08f81251992322c109c4d719c219dc39a906511ba3d5c7c29251225a03a202bd013016e10d463183bb19ba48dc42692550426015c487808c80af06fc0e0805700ba00a41058ca88427318c809884d24aa02dc21a923701060eec10982911912023402c88c2a4ab33740dd81c1023e038c8968f5124a1230e461808c99133374487c80b1eae4942461c1bf0382015c02e8029191204c4487484d816e10d491b901318c60eec0dd81c101d63ff4158811f24aa230c4268387011a017402c81311911495666e81c1037603ac1668caaa027318c8438cdc816f318c66e80b70d82404a929d057226d49060a98218a0270eec66e81bb0382333402f867b2026421c046880b070e3d5c7c288e3225a494407583210d4a1cb49205251893e12fc7e58cc8a25b0eec66e82b1059a230c655508783760704896501380be33740dd81c1023e404c015803301ca12fc6645013823e0eec66e81bb0382404c07280e3093e12fc15882cd19923f2c655888f1002230a809c11f0cf60eec0dd804b1956404c0268cc9064219ec843501381d20ac480988c2a25b00ac896524d999a083403b8fdd037e07040158033005210cc664512d806600c46648cab097e0b340754c6399b20eec2308c630cf63f740168c7298c7318c666504582da40162e083cb0fb5318e003807900fe01f400d83bb19ba)) (q (ReplayFast.packedGroup 6 0x4d7c3da924d0bee473c974842101da3d143609342a49b316460a92df24994e161a18671068d4b7e96f935f98b6305496192e927022e6c96a81bb0bee4d248e786cd182a10241fa92ab110a3fcc9af8b6f19ca21f442e91f5017a30aa9afc6d90ee219a43d992cb13de4a1420c90d91e8a0abc90680ab015e092c9af931f270707a447b538198b630543f28c58a6ff126c380537d80fa063a9a9c49509be1c349a9537b860e4662990c6010b1a4c8293ec3450cda49f29bcc83f105206a28c1c28f052e01c47b94129a30604a29bbc5f30dd61f329bac3b9057d4dce1c98428a6e301d40c4536f80da02729b6d0ef09824dae026836aa6d34d4460a5367892a23da9b2c4a920354d8e4199361905206aa9afc611030e07c29aec40b08262fb29add34916dd4d6634c87a4a6af09c474c49079072241a9aac6690cc61d0a9a9c4df0e261924911866f09814afe38592bea69b0a6c41b5349a5324b542fb81bb0f660fcc08f934d0dc24d2410184211e8a4d0a9a4cc1526924d469618c5aa69f185c79d534da532473c96a530d8d124c329a4d299256a4b52995c6cd239d48164508821096604ac2489204996718046594f218e3a4caa096cf21025946268c481b0a67317749a452efa62e010497751ada67239b48d68d4ea6734ce413682731cbd498e0f4818302fa498a9a5c5dd07c64d260a881c8a68f476c393802904a60c0212ad20b005209540c1931ea68b0f3c19782d0a6871ecc64480ed0c2e1a4479152cba59630529a0c41904054cfe0908d44a67b0fcc1a082cd03b14cee19e81d8a67334f41338d40a66f1bb43a4533582a247da999c3f304524b9297dc3f304524bea998c547008600640b2532f8d2a1caa996c6131ef21f6c38e9232a6571c8c905532987e61ddc37987c6a64f02ec0e35325819602c298ed31d107d3cce1f88f32a647119c26e527b8dba49ec324532189f232ca8f4c60f23d14c7e183837ea63b20a40d75299a532305298dc4e909654c66331874c920f241c3df53178082027298ad2831e6d348e6918d67024e37a2983c3f3260d4c4e6338cc704ea336a988cd231a32048c6a5530f998e32d41348c66a61b1a2c3ef530b88ca183426c5309879e0b3a983c22b0cc60d12982c3db0b9202c2981c06d013a003c08e49f78fc227da196c32d07b54c06436882ea5ff22c48fb52fd80de063a97dc041059d4be63c387d298c708ac63152f79162209a71ace3525eb01bc89592f38022063a978c07111194bbe00b80e49adf01c46b7516d8cbe00fc8b65299a5324b4a976c86d10494bae0b78a20a5d3047c10152e7854a3dae20e8f6aa5cb036c1674f398b1a3ce2971c17506bd4b8638b874aa5334a6462c52df823e48f2922c5f124894b76306841b0f3e4b3294cc7e525314b5e8d992d6a5b7180c7dd50e780f6439a96ccf870afd4a6608f9298a5af3d7c8ef84dca5ab047c10252c7829a4b1a969d24d18b14b461e7834aa59f1e7c3ef52cd8e2e1f7a965c39d16693dae38d8f6aa5930fdc9554a7b87c60f8453d52c781660712962cf4103894b0e3f48c56a5831bb463243af875e10a295fc6db21594af610e82d2a5771bbc16952b988ce122295bcce51f133e248fa52b58dda473a959c46509114ac61ab85ab03c53c8e79d816c8e0f02ec79142a385461c1c17352af8f0e40ca956c6131ed94aae37587caa5530f8c51e52a788ca1372952c4dd21620c02951c6150e36046c7b652a1842249e2774c4af1dd14a7e2d891bca53b1ee415483da86af06dc793886106ae21c2934c60324d149060709240a537184c7bc4805900a2102941c11725050b86436886104720e4417050d58822078a79ac11921a904560df83091e69043e08a810ea53348f462d523181e610449185297a3ea0ee642f883486bb2cd41c88bea85c30d741dc82e0a52b4034006900aa5271b5405e8da6a523106c947c6130e2e3de2946c07b04b54a2e2c68c38a513055c0ae8028a50f1dec1a4528587262faa859c51521654a0e0888028a50308e41c88e8e821f043c0144ad997ca05dc56c527f86161d7a864d0c9202549f61a2834713d3013c11849e593ca27a4324527b89361b2a93cc30900510d5e170835703b949de48087bea48317d40ec52338f3a49022e5c49709320aba263c5b90b9648cc2635275809a123a477cf4511de0f6a939c40708062b62938c04b1d152df62028b7ca4df01dc83b526d80ee22325bec40316f949ae18583daa4d303cc0f1526787b63d141548648962710dc589526584560b4a931cf3b1fed49867948428a4bf013422b525d803e063a92dc7590c91496630987d6a4af01c412b525581560aba928c22905a50c9e19383daa49b1fbc62b52478c2e10843ef524582c20762921c7250c9149063cb8648a47b31cc101523b89fa14f291bc2a9215948c630081e2a44b03cc5a351f98e3e42b28d3c87b0851466620c83daa32f05ec8c2c60103c145d62f19202a2e344043a2513385ce218443d512d8e1a1c4c324510f843a0a5a884c2a505a1160e2328582a2031c3c38a86489f8310447e05043809245c264fc607193d168e33e904285ff168c17f4ccd892a3332103c64f040d43de02f845e920b0fac48241df8c02077a863c3e9233143161359174a10f0fcc8d341b384e606ca73cc07521890b7e02e82de837300fc73c413d8372) (q (ReplayFast.packedGroup 6 0x180c793890910c207843e982e302de08da1dcc0bf0da60ee283ccff320f2473aa1ac5ef1f721f22393c2510e4e0beaa19c177270e323aa18cf27191e3112438cf271f750b76793886d10e2077416e835aa85f090c08682f6a85b15547155425823e5094101542b837650aa57ac17726392b6657a8ad8a85717dc79152e3881a4b8a7a4c6611e9150a6338877c81bf4fc406f8648a84f19b411a5371a83e4dc28bec01f061a45f2a12d2d526d24adc7c752e5843e4b9295bc42103761ed41fe92b690f3100c43c5423846600643188312a843183c7bc541f803e006408e525b9e76496c2e640df81be008c08e541d89ae121a8c5c3bd0f9108be8c5822f0f894e660de87b51e8a4e62920c3f924813d462f883f901b63d4251ec0bb025a28f2a0dc07b1ee149a620992689553053c554504f8c22413aa0cc547008600640b45379881e180c0ba937903c13d3e1828f4ea7a34f445e2541787be0c92a0ac04f059d504e0c38ce0a823286c14b5403907a0534a01540f848e4f12a06c5f11d113f5e34b8fd6a747090c9d1540b82a647da971c83f10de4b8aa04c29b07ce1fda971c305071e4b8aa03c083035d5016316866d2305500e43383248633036c0ec42bb90ba1fdc18c82baa8030e3493053ff87f60f6a9fec1470b9921e61c68878a7f719bc3c053f9859e1b049fbc66d0df13d3e1f48f4f27354fc6010801b02391f7e20d861327e21c743ef534388421ed40de8f4526863d629fac72927d94fce1c7835ea6871b849a153f18c26192491987230fbd4fbe1878380a7db090c20b8f46a7d714143af5211a4222faa9f4c7b706220f6a9f3c01f002203929f2c01f01c94f8e232848c9553054c5544a8787f62a1a9f0c20b041a0a3a7a7c1551e9d4f7e02080e4a7bb0c341c153db8dd61f120d4c12103514f66201840917d94f2e79393caa7af1fa455b53d58fd230b29e9c6b90e994f1614793c505294f461cc8c14a79f1d4c3d252cf88364b3a346c68d0c914f362f986eb21dd4db62f986eb092a4db27e6c7e917910ee68e883b91f990c5e3a992070f490ae618b82b89e533ca48cb53cb90f63392557d197155d3a0664583cf1d0147fe38d91fea6bf4d7c41953c9871a2fb2882c40319c90bbe1779104a78f1ad43a653c5808a12829e1c40708514f06167939f8cda4e7a9dfc37305ed4ef618683daa777012c9dcc667046509ce1398eaca73f011411942e9a0e644a2172c2e9076a0b9290fc66705a521e690f8878a4db1a3c936521fa43e10a29cdc3e90bba05540e45197881a465a717c0531c5d21a6434883ea6cf02cc2624f4f9e9e0c925b2c01100320272483c5e307e2241c5b2534985aa0b4499fc04b1f354c16010801301c94bce025804906854a965f5924398b648463c78c44a2df366c99f8de49b971c7c92148f7a7624bcc07342558d720a5a0aed3491b964e7c96a811f0406057412a81bb07ee1ecc20e8f451fe6473c2fb88850ee21ddc08d86151e761c8447b86fd20171b0c26f42559fe61ddc3b883f7239e047c95589ef03760fdc3d9841d1e8a17dc9069101048e1abc90882fb03b241048058223052105769cf92d51fe61ddc8e781bb07ee1ecc6e5811f0406107444285f726924a94183907102ba095437e42bf87c20afa12ac11b19c21854661936682bb4e7c96a91cf1fe61dc40dd83f70f66372c08f8203083a3d149a492ab0eee221495290d9055617dc0ae833d03b2039c00a920d009a06449d5415d9b964e7c3d992d51fe606ec3bb8885023e080c20e8771254a436415583f7060e41c49a48f450bee45bc0ec815d02ae27bc12a52a5a73e4b540dd83f70f66372c08f8203083a3d149cd9369273e4b541d393491b96047c10183f71fe606ec3d9841d1e8a17dc08d8ce10c2a1c6c79d92a503b20cc40ae8157260a01f426e52a58e364a948b753b78d86138a952c3cf078e4a929dac00d02c949f61fb927d0f994ece1fb801524160d1c0278344a2df07348b753b1802e003407348f799c2185424a84e30b9a15cc47b53af8046005407153ad8c0610540f05129882a44a29d5c6ad2753119c2455285a50a30521aec35d17ae0e545924f758c2e046c7ba53a7880610a29d2c6670cc60d2296cc4650c1a4b629d1c11b27452bd60bc817515e94e8e38d82faa3bb477417d53a18c7e18dc3d44f6388923d8a982c029021e0aac982539fa7023d846e5521185f205740ab810f24220bec1298028a73b0aac8ed42f9841e083417c538589363a229aeceaf1cc60adc6cd535b8cde132299dc343270a08c2838c7b920e11c8639087270c914c460c1817d005149ae3db926aa5a70bf417b92998d2a22327c7d2d3182917b62f68f8ea20b02ac8824dcb823e4a643d983f725aa06ec1018dcb08424ade7a2939aa49b28842bd84dc9b97047c101929925aa06ec9a483f70f66493495b83070832372c1ed4d23a622348c09081251b41372e2fb83f7239e3fcc6e5933aa56f2e6c9ad935d25324b542fb83f7249a0e2c8e78ff30d9a0cf40ec80b3256e30529cdc5f70376473c9a186c101d94e662f987cb0dbe4d0a9cbc4950e2e137a9cac6b90e954e4e2a3931703b14e4627d938f8b2e15029c6c5030b994e2e0a681b0a71332943fb5387907e4d7e41481aca5bf1d840a691f6a347137c26e849b234545be9c2916f0685493696a83f50376) (ReplayFast.packedGroup 6 0xdf43d6456b84c219ec02f925286ab1edc3da86990f4500160028cb4816b1edc3da80b4800b00240028c66816b1a5c2b587a2800b534400280b500ba161205ac0051e5e236c42a838710a63d5ca68867d06aa09843db87b3016a50a429dd4c50dae193c67340b58a7602d236bccd329921a9205aca5d199619f4352805d00663f2c04684e919a50016130835529a2001405a46bd9072071a05ac67d00ba132c1048ccb0ca214ec67386a70ca200cc21588dd11c63d5c1c38fcb20ea404c046849f0a123244027833902d204e43fc80f1016a323447d8c748a771edc3d99428800b53441aa82610f7217243db83d90b7e16dc3d9820b086619cc00282df1fae33ac103942919cd0b7e0028ccf219e339c33987b70f660cec3c1853b0a5e32440d18cd6800b531402e88db1fa20014671869311f2333a002c4cb05b60b7c6468cd30e6a238c1c388dd11ce19cc219805d0cfa08243dc85c907b216fc2db820b19423fa41589015011a0014016802f18ea324450d8cdf0c9a1af482a86d711ae333c24f8fd7109a33ac3a88ce6a02b53140938c751436337c326905508ce333a650c33b0672339c648864f005e405482a808d18ea333c08f819500f240340f28ca09fdf20247e890911fdd50a619d9428a9a30d541438cdaa99f1a5c348947286ab0d54004829486ab331ca67868b07a60f341c08ceb06aa32d2a67c20b0cce1ee43db86490d721ed450a87b3141e1f844fe503da07a3fbaa65c00918cd1a363dc87b7086a1a32868c05f21a1326e0d381a1193531be016802f18dd0d561aa87b30f6a44de5ec90c597e23fd63f28bf2850b0e4c60c40098512336c89b828504f609840044de182662362004cf2f196a331c33e8de11942431446e8f57299633ac1aa8ff52046333c23d8cd7001211dc665400980020114875800920a232442848ce706824042a65ccc7218a23747ab8fd10f7217241ec85bf0b6e082ca658cd71fe2333c21a86971fae531433686711996334c66f865519cd532e7e8847b1fe2333a862c20b218944de142827b0512098410588db19b632d466390c5a99633ac33e913719ce1ee48628ccb0d52231c34894cd99c61cd466954cb8cfa1aa43538651199653142408cd719a6425ca64c735199e531e3498ce2a98b1ee43db820b086619cc32446558caa143c254843e94bb19443278d0694a312a432b90a909e929365288a5d0daa2932528c6d30da22942813c651204d530e344869505211e4e2a586830f25432633e86a6863f0c7c86442dd880e0f7c182842905ba21ea9dfc3cf277d53060a8935f267152fe0ba8fbb071e4e1a478c49511e14cfe19d933ea97b0d3c79790229fdf1a1c7f7421b807e086aa5dc5e50a7a52e62dd8624a96f09bc73753b580324ed2a5acf530c3d419e2e885f920ce47daa59c5eb03b13cae2f285951e5552c6799907303c152be8639073191d52b624a8617037a1ecc17180ed19121bc436f872324b552ae20f87d8a9531c8c30984d8a94f1b7c85654a58de21dd43e654a387d20722a50c077244d4c9e2f09326a5871fac9614b5b87c62d6a8fcc2ad23f1492e331924aa4330fa490c539d82264e729f5c31127d5527e1ea802b0d9a0f0c16a549d806239a28fdc60d23f5472e1f391caa937103c5bd53e9837e4fa2631c66318c5428630690a0a93352640754b7f881210142018b7ea933007c0b2549787da072aa4ac3bd07052d6e1f68b5aa927005c00680eaa923352c1328e94a91f351c74882691d4952362df84daa91719bc22b5489880e323a86ac0f321a9521e306857ea90b1a6c324525f897e497a93dc649055249eaa41c3f70f9952068d9825b0832060c79b547f80ba23d2a3ec01f0022039aa3dc14302c951b6105946ca8f317dc3e65477891610cc2258648a8eb46b41938cdb18ce09b465a54738b7e172426c4b5b87e22d6a922c3f52489056e27f815a8cb30c2c32c537b837a4deaa38c5d711d551be1f181caa8db083c168546b8cda1c02a1ec3f525124a84a1e5447a88e3b3aa34cd4b04d23a52829c66920a61c02a33c6630cce0d12603c5d50ba2301aa32c78f181d518e7a9944ea8c30f8c1f08a7ca8bf16442c78bfea68b0fcc9a24fb587da3ed22c5c9d90b16277aa2ecc530b16310aa2dc3f724161f32a22c5b1288951662f984c0a8af059499d423f8c6208faa2ac6e50dd6115a1a3c3f525420d1c1a2820b2511514e2fa84c0836706cc734544b8416512aa28c0d30051056e184815a94ef18d432187008ee718b453b46598ee619628c9c00f001a0472295c52b2325499e1f992669dd33ba477b544f97f62d648378a9aa89b0874380544b841a0a32850d0a109b1497e335925ea07f0fcc81f53ef88361e5c9f74a7f87c60f841f28a7e866720ec0f0432786660c9a8a2c7b5060e4512a24c6770d493a66a248e8f1d3209d46a05449a892353c1358d44a89309b41348eac8ae315c486554479b4212bc75c4bfd8baa174c5fe52799e8a49e41ed54458b6a1362a21c5fd03c551066d182b71cd550fe2c88c04a87b076401485b3029550ee9cc8d4d03423852a1cce431a9a065470a54378b1e164461a4cd999b2352a9ccceab1a8a068c70645578bf2155a92ec58f181d3ec6025829690c3005c92e42dd882206dc16e47d388424e62171c5ef0c263ec43e28f591f720ef43918f78846f))))) (q (q (q (ReplayFast.packedGroup 6 0x19cc3db87b30a261dec67342df999e331c65a84f119d5089e673864f199e32d4675806b0ea241847fc876c844b02d4004848319b502d616f822505be333c10580090ce6161465a8009298a1a4c36b80051c5e319c10586730b0a1a7c11388d70b7e10cc2db87b90b920f647eb865d06760b7c05a867500ba0d54046838711c614ea32ecc6705be0024a62865d0d36333a338c1c303fd197616f865d044b0894667465d85be333c00494c50ce610cc3dc85c907b216fc2db820b1fae1a4c36b8cc7196a017447a8cea85bf11643dc800908661edc339878518ce235c16f80b50012531433a80051c5e337c9248c75005a19741138fdc8cbb1a2439b8ce285bf02d400494c5000a0b7c32e8cdf19b649243448c7519c642d498790d31922068c23f8cd68cbb11644738c6a85bf0b7c633869f08b20024a62869d016a001471787b500be089c32e867111ae0234016868c91af02d400281270d1919c640494bd1fdd197605a8005197632f492490b518e10b7e6338cb5000a0024717869f044e017ca62869108b202d41aa8cdf19d6492447a8c75198e049c8b582de86ab1a7c0048673000a00bc1aa92491dc6327447a831f19e90d560048673000a00b4637831f06a902d605a8c67000a002470386cd07ae0f1416a86550012001402985c90b7e31b426d465588ee0022325c59b0c49168e2738c2e89e309ac84b4355990631c4643947f18ed02d605a8083001253141aa822511ce12321aac0b501060024a62869f08ce1232136c31f0a8102d600494c5016a1a54239847f0cea0014717826d0e76193411386a511b63f446678ff1196909b6004847f19b5089e04183d707b20f34a3a9312816b00242399472801319740048cdb0416197413685850ce2192c00290b1044e00241aa808319a61cec66588d71eae237467380b526260dbc67582078cf21a8205ac207091e02d4675426d9996334c11383550cba002466d873b11ae3d5c46e85a31969089e66f822719a600149248ccb095631d2113cccb0cba002466d83550066020c32e8009091e089c3288fcb1eae237413684f1191a308c396944889e3194413684f1219232ea278c26d0cba082c2c286711a26081c278426d8cba00241aa820b19b6337c136866d0b0a32d21aaccd3044e0d5410586550cce002467d8c7d1a1a12a4a3987b90f6e1a244e7864898fb0d540048cfb0cce334c11380050f721edc1059249191a31f425589cf0d5a192232ac6550cb931b60368d928cbb0d5466746558caa336c633865d19be308e21a87b90f6e082c33694c70c911976665867719a61cd432886a111ba3d5c7f18073000a19749248c748cab32146338cdb199611ec10586550b0a19c4673820b0caa161433885c50b6e14f466984a90e761b341138c230e8e31b46874c239846143c66b4c23800a3f1c38d8c228cab334c254873b0d9a10d411387b90f6e16dc2e2820b19c61a4c32486710caa32fc23d8cb90a7a143c3a68c228cab19f4673865508f6335a32acc970ca932166338cd3044e32843388c84992f3d5c64b4c858e621c1436685b70b8a332c3a38ce7095211ec6428cd6994310d43dc87b70416119c3244c9791ba39ea642c53d18db143c61144f1816a3b8a260d0511e963f121aaccd31996089c3dc87b7041613041aa86670d1219242788cdf0952273a595c12f262d13c63dc87b30e821be21aacccb000a0d5425484ab09e234449248c8289e313046658355095632121aaccdb044e31b464684c1199611640028b2b195e0d547f1888711163f4444f848b0106325c7f884f10e7632ea636c4c1000a32843a692491906329c1aa8c6c990b11642e485bf09b60d560028caf18ea32d41aa800504da319c0368c84994f11642e485bf245d3286665872d19b6326e33d8170992f001408f8c6700da3652649c06502463762646c7b90f664fda642c12f1b292cae2e4948c94bb019447c48e78d1251ca1aac35519951e0e8a88f4b0f05213e2cd8b348f0b3faca3947838cf61cec832435599a60d5425484ab000a1a3663a924919bd19768528c848ad713e47d591f689831164a394355844e00145954353827e39e218fc04f0cb9089e00285c90b6e130c92484c0844b336c004c20b0cce1a32002ccd3000a002410582250ce21e0a112d4cb000a09e413e8261041615ac42788e70d361614a62864b044e089418f8cdb0e761a9446e8f5711ae33b40cd8ca6863f01fc130878506a60d5418f8cf319da33dc649873b21650c7e6658ceb19ce32443a8831e86a701fc3c28c9b19e633b467b8cf10e760d4a3c2c4350b6e171409f802922ae0f5c2e4856d1df21e14088913e91cf002466748d780664542427c84f0cda337a427c009000a082c3c1cccf0b0b1ee43db8435290915aea658009000a09e413e87b90f6e082c33a94c50ad616146858d11086a19b43244585800a09f413c8009299619d4a62856b0cf200243dc85c907b216fc2db820b199e33ac66f84350cda3f5a2b5c56b0e76336a2b5c2610ad633b46828cfb0cf234240cd8ca70af616122b5c627006612a42218f5711ba1aa466d40098012319c002827d19b6001413087b90f6e15ac21986731fd64344a6686a88daf1cd4671456b800a09e4663805f04c242542b543558ade0d522b5c56b1a0e069c0d0819b1a06325c6538533109d16163db87b50d32) (ReplayFast.packedGroup 6 0x2476a04887c91cb01c4316825a878b00141eb85c9078a16dc3d984c311c923ae31687a2838f05440e348e7879e0f041a140cf802a0324a2840c5802a033c062435596320e6459342df86aa0b7a444c0150cda016a05bc015016e001a424c01120711bee61987eb17f51b5e79394888867042420e8f64802b005421989ee8da310748c8468d8c121f5a219c4331979197620d8f788cab0354167464587da4ce2320c60d0b0d18ce75794b71aa116fe20a8c8e84773c94322826326ad009e013873f0e663c4a013cf110e6e3c5200ac0151091008ea488e68802b18cc4f7801514e2008c3dd8640804718cc4f780150476008c3108948804718cc4f7801514e2195200ac027002a18cc4f7888911d6179c366802b0b7e008a32ac921137919063208921138519063f289b8804724844dc40159372190400a8920803b0f141eb8005059d005631989ef047618843118027003a005401187b3236a3cec07580068c8b3a3c1338eac8c831c5c013463b98e607ea17fc4f902a20bfc43a4633804e10ce32a8432886f05a40ec4435a4c25222219c9b90fd62852072c0f31ba9009e21b8433004e1ed407284350be651643668c96886b191421a40e5804e1914072865d13dd13260bb8cb8887304c400340e5899203940138cdf002a10dc219802319b629c43198439227603aa319c5e911ce0f0c7ac44c9804e039426486cd0f6a325a264c6410c6632fc37e44398f6a182431186410c661bec21b84331e76132466e86d11402261436989d0886b10d44f740e5804e03943098a7113de252421ac43512c6280221ac7ed13f90396072868d004e1ca4013843919be27bc2c48435128a256c2eb85fd0c3d10d63098437086a136c07788cd1e4e26444ad8411288510e6072802719be182421a801d086e18ec26d40e593fa009c07286d7087227944de46d78fde283c21cc4390dad039648e89fd128a27bc00a802312c62a1c0728da10176273a4b1c7ed141d239e2f485be8c8b009c66f86450c46320a322c609086e10d426d801d0dae18ee0988623000e16fa070c0d91ef9009e4fe897b0c7619043958435086e239c01386070bce222426d86cd05ea00ac79d8cd3000a10d42198ccf195a332c8b68cb4804f27bc3f389ef0c7619043958ce311ce047c275897b0c66009c00e84370866258c322945301c21bec4a4860d0316278c0bb8e4091cf18ec320872b086a10dc48e810d09b6181c47389ee92f725ec58a8607136627ba58ac63b0c821cac21b843509b604343d98b151e7617a44a48ce303f933ae0a8932687730fb41dc4ce7800a0f5c1e282d081c310dc21985f501c2130a671c435086e185408d84da99bf08ec66dccbd13dd331e40281e2997f17cc37d4645886e10cc32285f3150e4ebc2614cbd93721fcc4fe4cbb834237f2646c5d7191932e61f194c0994f0c1c99d4ca1a67205448c44c9d8b1e20eca444c978056430a641c1bd190532460a994be991b187c7a99218907720ec30f4c87882252ba642c14f0359195621a84370c261952641c7b5269d31f637591ce98ef0fec37687c698eb0fec8d04c71842a398a475c5f311d531be9cd91ab0a3531b6a448177270d31ae06b924498cf1bb48844c238bea035c0ec4b3187fa076250ccd4b1a8e12a46a849498f6606ec2fb8f3a8daf10d400e84370046184c7b08fd8847726e411d89490c121b5a4a4c289124328543f28a0e91d710dc21991f0851317a485d423b9662181c11d86410c6610d400e8015086e10cc011848909b603bc82386250b9e17a42f586f901ca027414482d31432280449089d11292261427488ea943327f44f2c7ef137125ee4bd8a0113ca2862598c607086a10dc21984db026612224bfc5e1295d10e62f487b3086e10e44bf4b15803a00547fe8006962717a48834a71837617ac2df49e58fc2283a4e4c5eb0c4925fe0de89e492f727f43f08a148da31b444e486d512fd1b4636786d112f529ae302857e940f3b1c73382b71b3d27de2f489f38c0a18924f2c60b0b9926ce47389b30fd6281a473c7f311cd23d630785cc8c8b190431d86330c8a23d44f289f713e523d647a87e70fc6280247aca070fda2862473c7e71385235e1fa81649113179c90748498c0e2c4a3c2c3f3043a4b4479f476d860e0fcc8e246d7886a10dc32a468d886a10dc30a868c8d3b20cc45985188d1b042c26d465d886a10dc4e784e50c2627f432ac71709b116fe3da86091e7514ee020927489e319e48b1436186ce0d82235c6c10d8a0bf21ecc62d0c6e1bf20dcc1cd210a03a400f82b102ca14240dc435582a6053c53842df962a0544535426d80b20494046422780be00c442442259d9a09c475440b591124d92004c053000a3fec718400599a6002405a848100125314a678009298a00142df85c504da0894598846b0af908960048225044e531416f83550d3651ca1aaccb504d6331a16fc227044a0024a6286930d2a0b7c66b426d8012531413683d919c509b63498354844f089c05a80090ce600142db85c50ff609b21ecc3d90caa02d21ecc70528e5089e05a80090ce610cc3dc87b708ee1e141134355999e33ac2a58cd6844f002405a847728e6002405a848119ae002433980b508ee53143488225000a089c1aa8c91063e0b7a113c009016a11dca628691044a00147178315044e1fec16f43558012)) (q (ReplayFast.packedGroup 6 0x20c4a44934b13be27644ccc59513e524061f0840707161f9450886091f6a10a44e5887b10fa4524793883129124d2c4ef859513b1167e4f581ff1fe6356a1bdc20d041e10747f843598fe61fac50141a983720e2c4cc8f3b136a0d6419a814d023e3f644c089a307c24414201887b10fa21fc793883110520dec0e689011346006c012818912ae05d46c081a903b90dee78a81c512810d664da81b91e76266408f8fd907160844105835906f60fdc1a587791302268c4ec910510f621f47938831269625042cf890183ea33d40ae87bf8fd628422cfc9a3023e006c01282030312255c0ba91971c8616644ef437b941606e41c589991e7626d4108820b07ca26044d1910510f621f47938831120245d44a083f506961d841bd87bf0b161f94366908b14210dee2cf85d51f7627ac0fa895686b306e41c5811f1fb2266479d89b506b20dec2c480130042411c073853f03f6281c144858a940f047c0098021208e039c29f8607041e31cc7b5862516fe173c2f48a7f085221f44188981240625022c5ca0b0fde27e22c1c4890516121a29fc3f529650dee2c4811f0c7a18d4323821104160814101815d07ea33d42c5834b0f4a1dec7a781e70b050d6679d811f0422082c1ac820502ba0fd41a587791bf50d662c48f3b023e004c108820b00420d641a5854307ea0fdc4c08a0b01c6112453b929313950d6679d81b9066e17942c48999023e3f641bd8981297226640128f3b0036063c31e86470f521de408f8261041a004c10580210a7e3d8c91580e714ee281c4e580bd1b2e36041ac8daa99eb1ed42108f4486f7179431e820d041e006c01286470422082c30284fb242e48ac67a857f0f4a0dec8004f3b93320e8c0dc4ec39ab627aa568c7f313f1266656889b4927738046b882b71c3124b6496893b133139fe0e983da95a306e41cf811f1fb20e2c4c08e111cfe1e1c7618957080e339443d8f2715a2106c20b8a1124d22632568c957080e3c9ca4489df041a08441c48ad102de28440ee8f251e753b0e20c81f51e9e3b9a73fc20f042239fc50887b508360f6c7a781cf1d8607d4773cdfb13d53b0e31a86470efa047c1018957080e339443d8f272912277c3cf8f2b1fd63b9a73fc40919ca21ec79387eb13d607d44ab8ad124d2105c4c64e11933a047c00980250042038c78a894102c6053c6b84ad1823e07ec7a78f2c933f107c106820f15a106e64da944b27c20984106820b133e0e4c04d86b9090a120c23e891b13f238448268e5f1d223a5c74a8e7f0cbe13ac27481b91c1138461058ec31cce3b0475b81a509d613a432f8e11037327ac4e581b91ef9267ea2593e1041a082c80986b9090611f448d899f13f1404e04d944a933f3a947538e631d1e45b475449978bee2cc24cac997132a0e644cf4ffd8e8239c27fcc59b21753fde106820b1b2e34641328d8a9fd7282c7f5899c9fe3042417b4fef9cc635141328e8e9fd71d944ec4fd98026006c01081bb01c6001a7ebc6f707f651b20aac96902aa24a249dc14f12753ee63c78d369f57101c204895e93e717944f9492d82a2054c4964935802600848da92ab01cd24ae49580bd12693d9e009802101c62a1c9824f538bd2452437591bc932f0e3c1c989969e9f06ec3d983fd1e893d2e31e820d0c8e08441bf838508361e8a79dc0f313193cd630491ee9e5b1f945054f258f3e4332790c3bd06fd3c564a080b9130137ee4da8d5b8fe2282a69bc30527e51b2e36c8d371ef216c42de8f5907821b2a69bc3bd07923d642da86ca949b27447d44a358f36344a518c38d1e9d28be5268a2f14621b3c51a4d2d837e0704014843924350bf617e8d371ca606846fd42fd85fa34b40cd8e1e85fb065c0ca8d5a85f30bf417c810e9e271834232902a9cf71ebc2ed88729c6320f4418934a855b0ab4a534dfd8f361e543244dd98bfa4352160c3fd0bee057c1604d07a3ee341c6474dcb88ca521a444c2a5111136561528f6511130bdc7a18889059d364e15280cb0226476a689c60f0fad34462038d0fa70e0782686c3f70f91342e30485e90fb6230c7bc4c6f8bba05546374d0982ee4c82683c8b3107d3416391871d0c91340e1b6925685970b1416583da922f509448b48f989da3f7c47c4cfb814a012400a48c38d223d64360816c807700ec4614cf78d821a4c32444c3889a03742614cf58c0a43ea199c5fd0666187a679c61309361c7426f4cf18f5245143d14ced809a497c22b866f0f99005600a8f2c99c70054a564347802a0d1a66fc01524cd336e00a927a99a70054a2d4ccf802a4a82665c015287932fe00a9278997b0054a1a4cb5802a4a22171c01505c5325e00a93108fbf00543ef4721802a1c82641c0151b952c5600a8f2094e300549a94a15802a4d1a507c0152345280600a912c93fb005498a49ef802a4cb24f2c0151e69278e00a9282821f005408748ef802a23ba4e8c0152465016e00a805a8dbb005436e49cf802a44024e1c01522e105fe00a817e937b005490649b9802a488a4d9c0152415264600a8f66930b00548e1497b802a46c24b1c015222d23a600a8ff6911f00547f54801802a3ee20b6c01502d9192600a86488053005401441b9807e04d402081b9093e0c8422182b1111e23a4400917692b7417452e4949824a3f720f7c07b03de0ddc7b749458092437a490c13f21ad) (q (ReplayFast.packedGroup 6 0x182431e8635041a083c323821104160a3414883a30e820d2c3eb877b0b2a33c2491c6b924510dee4a884091f56264c1bd892292a324444df8415082625441bd8988a0bb053c706505187ee1e0281cc1f9066d1f0e1ef87c28f7f26d43df89ea95a326d456889ea94170f8c5055015817e4a5c8375001941e115a7a2c7b508363d122c5c58b1369167e2cf89b4925b18d4009801b0c8e00843bd834712593fe60fa83369fef1c5c9564ff187e645127ecc0e512353f3e20e89169f8308341058fee9f5f08848844f6ba36647943eb4f678e961b043a64f63852a01141474f4f86ee0dcc1ed4f4b861a478a7a4c63f0df9285603f8a149e7716f42dd8fbf258e3d8a796c4fd11e115fe47e88d90afd3cae1fe94789e47198c33087c49e3b1824325c5e50c953b0e19d8f9a9cef0b24161907e9bbf0044006818e9b2b38bc2624d5d967e2c9c3f78b38844b08947344cdb992e3382656c417054a0bdc12787b307f632b44c281bf277932b61fd87b3082e0a94a4f8fa11b29319e71081951ab90b8620582e083db16f40f642cb800a0b2a261c5f50985071e2ee81c698c70f1c9df4975995e25d2598c417285d28560028e76941f17947fc4a038e823d22490c049124127be2f994a48437197c10d4585841a16124e9c6e3246d26be0028cac866b0cd40e78166846f104c11b42bb87ce0aea1abc40b06ad269e3d98f2293471ecca1549958c7a28521d6c3d524c50d461d68350931b06fc8be48f790c223da4c3c60d141d25d634a948092e3280466d487987be21e24b7c661280925b600993b292d719846314327800a0c9a4b4c3fb2685259e20d89ee92cb20348a181c1037e11c4067802908aa3f3a156c60f1f5e0ab46fe495f8c1e37f43ed493b861e1d7a49ac4fb0b2e372a495d13505a51ca68668729055a27421acc3fb06b124a606c92ba922f1ecc9ff4805883e0f6a32ac3f90ca91f0e2039401232d171e1c68305282d0d66376946c86370fec63341a99e82072a0aac0bb1009039618d815507f6039408f820f041606a437682d7239e3d9a18dc15507f6275c1ac41ed8b8613342be4155823e004c010815501ce038c0e992ab023e004c010815501c63d3c0f6841f01ca06a60d4811f122d07b608f80e50406047c009802102aa039c24a80e31e9e06ec0ea81d30f66190c31e89d703da07ac395880f0b990556072811f02aa0d649e694250636275c0d4435981ca4ba218dc3fd040906a61ac89bf0fce26ba0b5c5fd1f81055608f8013003606a404e81a901ca047c009802504160c6c2fb85ef125608047fb896512de24d41fb87c302d6055449d431b8352039408f820d041e082c2e38b31125608046b88d8b1fee25c44b5896512da24a4273947101de24d41de83f705ee25a44b3831b140524d64eb895e8b8f06a4072811f041a082c49a820504063d3c21081eb12be3fdc2e381211a8234f4131898c92bf25c44b587eb12e924d6072811f040a039408f93411e9d039608f801b0bd2377c7a783fd01ca46d449a81d903ea257c20b93f1130d257e6ef83fd01ca4aac08f85e9236a07d449a81d9136a3d3c4ca895f1e6a4fc44c6c11f003606a42a38f1c930f06a42a38d2292bf009400d8189080226344d3895f130e274c0ba80bd1b0126364ca89a312ae26049e592da81cb26d46ef8f4f01ca107c4fc40e59bbe07d4012801b1bbe3d3c761841b0312047c9f889a312ae26340ba80e49d8727e44da4e11867a0e8a6efcddf136925e66d0873d1b4d24ae4bc892a9bbf3b0c8da8e111bbd264e20484051325377e76191b5023e3d9c3d98ddf1e8a06a408f8013003607ec04e841903d6265478ec3a722dd27164a089c513013c5623d84dc9d8727e491689d707f638461fb8e108e0f03cc2748707255127e650887e913f120166ec80f3100937ee1f185e103911df61f98342866f277c480877d125a0cdc2cf49958726268a496c63500260094323820b02ca4a1a3bec90113be1df44ca8fbd0b3d1df631a8013004a191c3be81631e563fac496490193be167c7de83a313be167c7de8013004a3b0c4cc81651bf624041d34ec38c6a191c4cc877a92f302e405d89789c4f18f4323903323da4a3a4efc9410b3e277c639858a93bf006c012818b13be0e2c1c98f4b1345277e1f189df12ae10d62038434925b24b47134dfb8422082c8604a7789f231ba36bc6d7105d167e7968a10866f17942ca9106837329dc48081f913d6240419b859f0c6a191c3be81b907463d3c20d87bf13690cde19b89b49ab71ae4970433794ee24040fc83371d8533d62fe8fba93e733244d14337841a082c53b81b90b3e0cdc480833d0bee076409a82911846190c31a91cf0d721bf2480ca770b3e06e41c58901136a26044a083e113e60e7c3bc89a313b2100c505cf41269527ce4da8941071626744f983e103ee0dec4f5898d243210147a049f3928226d41f0895703fe101c4f94901837226d453b89811282282c3f889eb03ee24044ab49d7837a33d24e2c3e31f6a10a443e88312696275c95589c494ef06a448d459f8b3e26d40d481b907160844105898112360f840fb81f306f627ac4a0898d080a10a443e88311e3a48640a6899d06960fdc6ad4a078be64f6a2cfc59f12ad280e2028fb48b3f26d40d481b91302246c2cf81f912820f84203838b13e710a443d887d1e4e) (ReplayFast.packedGroup 6 0x15fc4fa92b712a922762bf8431085e06dc4fc860102ee277c45e8803108a07841db889d0ba226b2538d42512312936218842f0f6217fc43a4497892e019a4c7c431085a263a4b2c80d12ca041c21c49eb8c0227aa508c40513c928067f991cf0cd21b644b8903293f318044ef8fb3291112c605f84b120dd27961f183991e82431a4eec3cb0786259a441c41f12cd21e60bc88788aff220c4ee857f13ca0a244ae445188a2485a4f2c60b110626fc4ee8a0c937f17a43124883936e16242cd89bf13b610ac21888078bba054434e934a8767220c40383b3085126fe2bf89be93bb15fc4ac89b713ba1fbc4fd8c73142527763f289b6937f25640fa8942931f26fc45c85588b9f46ac99c457f8afe17a44fc457f8afe283450789e113b618040db8431085e163473d8a008aff279450687af0c0a18942d985cf08ca521c0b7857f082a180c508457f93ca15fc4cc898f13b915fe302862508ca23f42d990370b6a4c2c2bf871d0faa04cc4af92b30cca12324c7c9e50c0a189423288fd01de16cca43816f0bd628344a18f31105e3c9c0ee8411131e3d845094a11836e10c421785af108a0782500c8b913bd15fe23290bb1ec23ef42d9857e93f3279485d49f3886210b44f5c17b0ab222f4422919693cb16642c4842b0862279445889e10c02277c45e8845291227ac4f989f91426280449985dd02a21462500c60113be22f442283fd12ce27f62008c8e93f318044ef88bd108a16fa4f9c5990b3627842c4860113be22f44229489135527ae2cc859b13ca27842c4860113be22f44229489135606dc218842f1cf626ea4f2c59913ca18044f049e5917216244ef89e093c7106c4b349df886210b40bb85588b4318448d2451d8a3a168428f49d9839a50540b449d78c264b324e4d381139227463f887eb18c127269c089c91839273e661910a93970b0c193410f821e07c24e4c7e3183d271615283bf061a0b447a1804b005115162f8820f0a89270e86393011a6d26fe217843110e526f636f806693730e3c1c98bae8f9b17a43e649b5978a30e43b28c58936701249f2816486af0f943d7840707260d5c8d349a78e2e4cda2a7c54f0a9639424c8cfa91321268e02793b8933f036494f499d8c0e43824c9ce511cb2152c72a4991a48e344c0c649898d824eda4c3c6690d86019a009c0131959257e009895e855b004c156472980261ca24c2c01319b5259600989649303004c67d497b802629324bbc01319ed25ce0098d0492e3004c6fe48c38026230a4b3c0131a15031600980c4819f004c0674015802600524abc01319c525460098970929b004c6694941802651da498c013199524b6009925a9237004c65e4911802632d2480c01313450b8e00982e2918f004c64b47df80261f7a390c0130e4120060098c828f7f004c58a477b802629c236ec013130d19260098a008c8f004c4fe46438026259a31ec01313c918d600989e2821f004c087459f802627422c5c013134d150e00986dc86f7004c4e743598026270a0bfc01302fd0d2600989bc866f004c4dc4211802626ca107c0131321083600989848417004c4bd416d8026231a072c0131001037e009816c80cf004c3244029802600a2012c2cb04610086033906c803742043e44013936a004c01280df04c218f431a820d041e082c35d823b07520e9c4fc83f7228a2d7c9274013936a004c108802506b2039406f801b0f9e10243df8981123607e409a89411ea6272c1ce8fb48037009400d83f706b2037c130820b130226741cb82150752398a00dc013004a0d6407280df2556006c4c089cb14220f844eb8b1312ae27ac1ce8fb50852250443d81bb1e4e3d144f9401b86f61014203899f13ae2532009c02506b2037c108848504c20834105823b074e083c1d483f716be45143df80130f66006c0108cbf1fb207e419b888508020e2c39689c4866f00941ac8211041a037c1058485047609841d48885074e083c1fb8b5f228a1efc1c58589010603944bb891103f224c41f68ca113b108460128fd901be26d41088013004a1ecc1ac80df04c20ea41fb820f00360834105924f004232fc20083a7228a22141c589b50e5a1efc0fc89c484230e747e0402581be09841088025074e3ef42cf41a98bd642ea012c21103523b9c4cc80248423167c713858a804b004c012892d02d106a60d4820b1dce167c1088349066e3c747f586431ce5084606f826104210d261058337069108461d3837119d106a60d4859f25c2162a0d4c1a90422037c1058337090a0d244da902f1f81084606f82610422082c19b8ee70b3226d41d489df07ea0d2a0d4c0df041a082c0d48e151cd63a5c1328d4d066e120c76b85431d7614544ec41a981be083410581a91c0238241318e0d1dce167c4da86091392240219bc6350c8e0cda321c0df041a3a7c1318eb2835306a40dc43379dce167c78e877a837306640d18d328353120c0d487610a26150c4ec41a98c6a191c773859f1e3a1dec0cc8e4a81bf037c4b981b9066e0d6456840df81be06a40fc8fd8835325cc0dc80df1fae082c10783fb059e4c14809946d0d9a00ac10889170716100405989b5139625042f083e303510cde77380df8b3e162c4da8609133e25cc0dc86430c7a18d4107864704160cdc7fc903903760fe42f580df28da0b3c31281cd12a21c5c78a49519e8a)))) (q (q (ReplayFast.packedGroup 6 0x295c877928f228e02cc026836b0ef6185489c89f30fd62acc57d8b990bae27c4a3749f3952e2b8c5c185d7039627c68398dd88ef712547e4877a9377271c10280dd14ae303c3f589f1136e17dc63a89ba93e3037495b8c5293a7274c03349ef861a0e2215cc85d07be101414d82b9281127b606d802893cf3d845c149e182a606b24efc14726f9276e3ac81470a0d275637986e100cd273695b8202938f295ca1289c712a7254c3f987eb189d271e1018205256e03720aac4e702a927162e6875d0a0d14ee29d8ffe8ffb1ff45e049558812255222ac7b50c2e3cb422a47fd8eca30d2315c7fd0c55270620f928e93772e5c5b68af902d6309a437c35103ba1e1c4208f270d1a218c43d83af8e0a0eba1a8c407072605d40ee8841107e3c9c431886f10f60d4206ec0dd18a126de7b08c5293630e645e049ad8896451a4d3c7b71f41037606e8c0f1ec226aa4d2c409080e2bea2e4c59f1911037660785c9134e2692005c0dd001518ae06e862a8ffb03743fe47f981ba1fe24d3c9a7038607ec63989ab8fca314a4d3c9a714ae266c1f287e515f2314c947841b135249844be49a987262fa24d3c7e518e607d455949a5931e303a4d0c7ef0fca313a4cdc407080a2b324c7c7ef1895262e38d90471f2e26724c1c47f228d25f65cb8be9081a4892367c6cf263525860a7815117752576206817512970544a58481d81e604ac40e881f1e4e22848ca90d48b93252c6238a570406509460587e518e631221d6c4191e6e0eb446385c907ae4c924aac4051731252e4ae8203129631cc4aa495d840630444ae87f318990eb646383ad093a4c924aecc110fd631cc62a43af875e0b9a4acc405053644cc67249558fda1fc4606495398261f9c606494f81de3fda4a5c7e30fe2304a4a3d0732431250e0ba8332927f05d45f4493d8a86271249bc3fb12cd1b5636a901492674b8c7dd46c798ee1bb499487710c92254435687428aaf230c4bb857c89ff183c1de83c31ef248744af44b18c1e13ec2f787b30f8a3d643ba83bd0786257c3638f7888631e1c8b3442f8d661d3206ec9b701ba155c27f87eb251e284a215c5ef01ca1f1206ec55709fe1cb41de89b70fe21fac5068a130862108420d89cd12b226942fe80dd0c3a27cc36589e081bb155c3f58a130fe2283406e85d7085610bc4d384b113051b2e38b903308ca28d4365944501bd24be1a48748924f462c9474925892a3efa48fc50124fd162e3da8f79121e0ef42c585cd0d863d622bfc70b0d951156229845512e610b47b640dd8afe03744f648d18bea06ec24a860d1e26130c2e68101020e140c014489d8c2206ec24a8f130b9a130c28186348a2f18440bf81f081bb03744a1435f8d16227435d40dd86be145c48f40cd819a0374014489d8cc61984795451786be145c468889c88a31274228489d8b1e2834509889d13c111462f8818502fe083c228491f8b22276a489c1bb1d1247f424e820e86bf0d7c468855691e305bc2c348bd8f42039245cd0cb0b0d0d7e1af85568e5317dc9c8435f92861ca41af8a0d142626dc3f98a0113f5227627f91cf1fe61b6407288458e2228d20b0c5f709f61de40b0938e86bf0d7c4f047298aae145e3f889b681fb040c07e802889ff26dc3f989fa876f308c101435f9286155c1af83b6885b10b44784431a55627ea1dbc557076e05dc2bf8203023e254c3f884ff12b90ede28b8557128615fc1db811f04060d7e4db87f10fe61fac1af92b714250d7e4ff8c73142d0d461a8835e876f0edc4a1843109ff22e43f5895903e64adc492443188621fc445c443192ba07cc48f442d89fe18d21dbc42d086217e42ac88bd108a06dc4fc81e1232e0edc4c785d30baa24cc4d581e108224eb450989bb1342262c4d483fd13de1ca22abc57f13d9145e2bf889d0a2e244c49e89550aae249c4f8857f0fca26b2493c509123215fc2158961135a266c204839902a6249c43e88b1140a1472493c57f19ca2a1c4be491987fa17dc676899700a2213422b866b1e5524160d892f70a31155e2bf889d1226255449e85170aae241449385d90bb6271c4f8857f03e6246463e9424924f15fc2158431149a22bc28c815313a92416215842d1a0233e423d8c688aaf15fc44e891312aa24f428b85570bb22414396857f03e629c22abc57f0856249c0f9891902ba266c0a98c95039a33f40938556924f17fc3d8842b086229344c788af124d2416489857f138e279c44e8955127a145c2ff87b10a9224bc4a7857f085e05744cd8153120a473c4f885db0eca15aa482c57f0d9a1bac48289f0925f15fc284842b0b3a3402493c1950a31244e28b88d18fd626da45cc91312a5155e215842d18f631fc2398c788a2f227428b894b0afe24f42e885f9113a249c2158431085a32243c385571172200c45888d10a32187c0a9892f1362251c1fb87d3126e139449f49b18afe24f43f6893f98e624fa28bc57f0a2e28344d889f50fe227024d8c9b10afe25543f889529363277c3f687f118e626c2489c1f31225277e2bf8c7313ce1fbc4d649d5933625862bf815d129f07cc48c4517885610c44ef85f90ba2253c4b089d50a2e28163b08ff293ab22c4467861f15a2275463e8a050fe62702568c4e703e624924a7c5d10bf210ac218842d1fe6473c95b87610cd2145c45788b70ab205e4321894e93bf) (ReplayFast.packedGroup 6 0x18347f985f7239e19a436686d908ca114430f88cf16fe228432484b309223f22228c3fd037a1624a1f8e4b08a216827d5c7cf139b18644e448d382aa320c4f88b59199618647d589cd183d207e2e9881f1042228446984b30b52187a7d5c61913922e24639816b15cd332e6418ccb0df52dfe467920511a527c60aa86191f562dfc4e487eb0df62fcc5d18b77017a0e4c6728fb510fa27c455e4fab9996320e64187ed192e18644e64fa98fe61fac62f4fa18c321fb44e6c9cd04093e5e48889969f0308d4027804b132d2c560208b149ee71834725919a9e973d7c7b9871309b93bd677a8976927b0a9449e4f49a8464b4a7a2c0450086239c97d425784ae18347e390e306da161a7a0c04708ad3cb63dc938497c3019c4ea8be09dcf1ecc8e785f71dcd37ae6f581251a9924e612c91b312713c7637793d29e2b0264226848a9e27352c72081951c253b9e00d89d49daf1b0434487410e553a7e334834a816b35246a38d511a8202d469e4de39bb637b41338de29d2f39a474a82671d993a265558be3177a2e4c20589c2927b093c49e80b707b524f618782511279392e3d985ef1d1123d63da88f49c4f174c2e88c249c13198490f4dfd879e052c4744df38c1e4b3a6e1c4650c1a1234959930d212537069f5895088db11b40404db988ca23f26b1c9ed039a06060c08f4a9a6f0a44a618f729a1751a47544d05808e522a680c07700da0a5267ed43b2732069c0d28d2899f718b47e146f99a9a067c699446b88d61be267cc1bf1f0133de8c382d284af3d7c8ef91b304ae4794873483b8bfa20ec6ec4ceda83e464c0b44ce3805227b40584cdb8fe2297a669c57f12e2019c3888d1282ab334c0aa86ed239e429a669c61913920554665cc7314dd250e2c8894282ab05545248cbd8fe6296a0aac155150e1fb63f68cb58fe61fc462e41558c32055465a8c970fda17bc4b48202996b05543f987eb0fe2317c62e8cad87f617bc25887c90dc2039464ac723146905566418c95192e1fb47b0932918fe2e445fd8b891536055457347ed98321fb460e4c9594de320c5a590a7192a325e60f87e7183132567de92b717060e8c3818b5f1df52e465c88ff3239e28d43708210990729bc3f887eb0fe618641028c5d256e317a63fc0ed19121e544b94c7b890e011c2464c798c1e47ba634c2a9257d312634b868b0919311e4b88d12953b1e1c644494d8be62532400c801055917562ea85d7153930de1528fce98532fec05d8a9a8deb1bd45294c0b837e4e3251fc49509b233344b94a1d842628740a78a3e97f31234244866508ad2f8615482d4900b1ed4152880497870394394489d8bea22725ddcf870b0d211e42382169733370c6b181211be52e5e37090e91e552e462fb83f90f7e1c8c79589d51186247a5c1cb8313722f62538ca7115e5168e27585a2970726e45c147458d6a1d125c1c39917512d861c98bf096bf2ebc60e876518092d2e27584e717f11bd652f876514811b8e37a86e300cd0cb6002832c9687104ca4d44378b66140c21b410f883a043a29ece2f1f3614f22d0d04f0b421a5c48d4ad3854a2b4a58ac043132d2bee0b480290196265a16bc2a905ad2bc6280875e95db003c0b4899695a70fe497249ed819627b2568c6f30f012b363768f42956716446214a97861a245a53cc2a5059d0d6e11c835a94e31d9456a47e394c21f8c52f4a4d949e139452d4a178c623d22509c59f1451283600c800d02d126ee389874a934b007c0a0911092ab02f48e54351a86e311214cc0dd137617a41a891b505321bac63e87c5098e181c877877b0c774dac8a34299853207ec4dd835101ba181c2f486250c7646d414c8c0f141a284c61389b112aa26947da8ab09427046c38d8f9709b928364dd835101ba17a41fb8a058f923d643bb87710692280632489ff8d5a1d2a4fccdc11b7214546bc49a596c229e45a58b430bc2284231dc3510c760a6660789bb06a203748da8ff3239e1b9436c86070bd2189450089ff0b1207d452b8a0f1fe6473c3728781136226943b086cd07fa06ec5b68ce510f621f443f8f27105228144fc926922524b6c5e08299016604849c58996853321743d982bf23960a640a9801b1722105c5f049f995da2b4c4fc8af0940b30a461b89f9178528063bc89f5923227d24ffc607239e1b641fe8717206624044fdc68b0e9527e605e8153239527d63b882110c924eac9918467208201b426c8997139f127448849b78732053c962435186a2312a4abc4490b3612221a8c9b703f6303c06e89bb06a226dc1d784950c0e17a43d981bd0b9a255c64480ed162625a43ac872312e63f9c28387a9139e3334008836a936f303c1a880dd13760ebc24a8607037617a47f991cf1f921bc436f80671353119ca54497d9e4e0f7c4be435186a2312a383c8c306010d4660783510fd226da1d7c7e918a50d463838c4a83bb10140ba8351075e07724bec87b073210a2383cc27181e25f43f48a57181e26a45588b970e0e2be24d4c0dd137617a45588c53172e0ee44b48b6c933717844f2497d981e1fa406e89bb181e295c6298607256e266c1fe89e315f22e5c0798be912fa26a41a883af90823c9c3c3886310f60ebc3eb49f39f924fea4ddc9bb188927c642e932b23e9271e24d80e49377271c4dd80dd25560f0c1ee83bd0be61bac3e28c7d150e)) (q (ReplayFast.packedGroup 6 0x55414c49f580da2caa4ebc2a51915270e7fd8a14932b09fc68142dd871a0b724a1c65120b5244e2c79066920318f44ca48f182f23ee21e5c3cb1a590be620e82f8917b180464e461d87fa240230dc7b3037a503424e860d030e330c08b88bc8adf03544cb41ed82c218642b781ed0df515be0b0844f07d115160808912889f1fcc61741ed98e6270a0b0c56f08ca0fa40f6861d0c361394273860d0c32275c0b08545139105860f683e909ce139430d861d0ade275c4a187eb0ba618644e18fdb160e0584227888513ea2af20b0c4650c1a310c51a8abd07fa05847f991cf17a243a490383490732054c480875511e2344251ad34b105e3c9c78d81e302de03bc6dc8def07ee27d64f28bd093af1fac30687ed197a2bfc62f8fbd17de0e4c0ba8cc91a2220f441f8831105206bc04189d709f6165c2f782e3206e48843cd879512e6162a4ebc14d0f6630f49a5815315722f2c0dd85f712323fcc8e7899717224acc3b883d9130e04c48fd456f87d207b427284e70c3215bc22887eb0ade31cc7ed8ba3021607cc2028cc31b722af45f98c750726332a2b7c7eb197a15bc62f4943880a101c5674935815e0aba489c1311f2d24262028409147515be63f8c8908421194306810b09b6288424e856f02fe31ec04b86b71b8522be2bf83f70a2e08442d987c70dca0d244b8927e90b71fc461843e987d218644e484650c1a0fa43f685458e2e3c5c2a290328f43244409881d88aaf10542ab451f8fda1864228cc731391113e1fe85f703763cb45ed85f70f662f0c4898131132d104e3068bba87d3113c37d81ed0c3a24240f6844f07d2174c2288943239e1b642fb8ff303761b940b08f730b8648045c48ae70826155c42d88af0a3e24d42cb80e5206e1c4c3d08c491bc24a9a28fc5f718ea2d645d783e71712473c3668ff30ec230140a9851f095647424a1c44f183d05868e786d90dca17dc63a8ff30c1a05844fa490987d245622abc4650c1a3c9c48481e303c203bc0b792a71f0e1c1497c858687d3113c37d81ed089e139c7ed810b198607cc22784510c2206f42328db9254e3e1c63a921d0e26145c60f87b116862e245ec8a9b175e2d64a2781b507d1145e1fb82110f91114664b844f88a2275c0f6844f1831114663981ed0842183c5a58c89089e291c08584651e6e31fc6dc84db0ade3c8c24e8c7b0a2d113e2728bfa83db07b422787f11742113c3f581ed1746113c3f981ed08a218644e18b9e889f2e240f6c4510c3207b422789c9089e183c3f687172066119478b854592e21acc970444f8fe61fac2278b070bfa10143f586fb0a8a22145e8839907be10a443d8f2703c205bc49a45458ba61fac2fe840518862acc199861f02de23344678f271062078c9a580ef157a17dc1fe8dee89ff0e641ef8428889f113c202854509f617bc25888850aae15fc37284ff19a618e448d45578bfa3ef43078c2f17de2f2c2e9817512660ccc3c385892069151630c844f1f7a101471389c317de250c61e444f8c32270c57f41ed83da2ff4228861915ce27243f684111f7a320c0dd8bd902ea0ccca1f84fb0be223d438b903308ca24d4796849d146a13743ca806726e2041c9aa844f0a8907b62288cef03da307c20886fb192e18348ac85f707fa3fcc8e786690db23bcc2c4943f09f603943b7855713fd3bce1fe85f70ba617f4199861f02de2334793912901de37ba744cf2d01c937be3068465254e3e1c46185869a2741bc5ae41ed97f633bc20885d31d1206ec2fb8ff3239e19a46f785d31f7a10442fe8bd9175e05d44998f7306661e1c2c481ed1a2537be7de8161287e37ba744cfbd0bfa3a24a1f8bd9153622147dd8947175d3a262e98fbd082237be199817517b133be2288ae6990711448ac4729841e1ca25edc71312352f0e0dd85f71e5a1ecc26e891308de2f0a4ebc61913871c5c2bf860f1a26508451a83bd120207fa228c61908a2272463987ec903f10840858717249a275a228cbdb138611443f58ba288a32f6c3f589c30c2206f430c86fb1906055480c8b7708a202f40c38cc3040a03bc0888117239e04ac45e86cd1566207a641c7eb080a042c0f98cc3157a2fcc1c98c8319973ed45bb4c838fd61fcc7798c5e93872f6c63989c313e31fcc5cf49c39996042c510816f198607cc6398bdb080a1fcc63f8c89157230bc5f787870bae27c44e1932917952f6e5c487b30c2206f47448bdb1996320c1fe91cf1fe619a467786d91bde10640c38cc30222045c92a88bd134e43626f7c61908a24062677cbdb1996325a641d0a717b73a2408581f31986320c37d85d3153606d46f7888517060e8c5a28cef105e2f6c2098bd916b23eac5d74bdb836a2f6c5ae8bb108163eae14d83ed231937be37d85d3287e307c2fd94630c3d320e08581f318fe32240768a2117f615bc2ba857b0ba63eac64185ef24420b8a641ccc307462e0c5108c890ade50fc6418dee9f570fdc47e88c29d1305540858e89192e3bce6dc8c749d130554085861112d2322451085b50af6136a45ec5f70f6613ec1078f2d117222f43944ccba56e429a5a2d06f218e2d12641c78701de28840b7856f1d12164477949f195722fbc5b983931f690fa61f483052699234e1fb87770f8d16860a88baa88a3055464189f116b2332c05e861911a617ec7d58b8902d62b9c10281bd0ba6) (q (ReplayFast.packedGroup 6 0x279c25984e70f4112ce2fc87eb0ba6187c46688cf116e217445091f509662e8c24885ad0c2a338438d811b02de258427149e7817a1e860f990188d8f1af427b83010fd6174c0b08619157a314c2fc858f0f421b1c64b80bf20de20cc418882910fa279c5e88885188616740a882ff19323204502c0492931279e1cc84a3140205bc6708ba28d8f31d463b86c70bde1d845e88a7718851e8630f8c8d119e2f4441888852696310a35ec4f70f423fcc3b083fd0bee0c043f585d302c2314c5839489107a22c435e8c43281628145e847a182c213dc18087eb0ba62af46298b07080e5224a57883d17a220c444286c716b913de3d08c7306021fc4582816106021fc43d084f713ce2a6462894891e4e21ec3f88b75251e3d8420d8ba116c2280254cc7f118a22c1427384070fe2336c8198cd30f0e34246204a0187c2101421449e78ba6314445e8b048f43274418044f786022744272cc7322b1128e1cc8c848603128c18084e5154e4adc5e144e58946058455384f714021f9c27287a1153613942e989e70bf2163c30f88cd119e20c44588b4520de2ca44428b508f43174c3d09209296a2daa500c4f7154e0c0425185d302c22a646068b570bf2163c05f906f07da20bc41a8831116e217c467861f09ce291c0858bc319123d845108787170e05bc79c8c03106e0b8a27bcaa70602128c0b08aed09ca2a6c2e98bc312d217bca2f8c0f0bf2187c46688cf106222c45948c0486eb1f741a54333916e3ce217fc82f05fe20ca180cae7094628048ac8aa7239e3fcc33486cd07fa17dc0dd87b50ba605842fe8b4b0dfa1b1436186c109ee1394607858f02ee187c19988cd119e10042088f27116e22843ec83db03be1e1c077855b0b5a12cc059899710a20dd41808b8889ef1ed4606858f02ee184c94d87d70b9a10043c384f719652d2e5009159154e174c0b08aed09ca473c3708ff30cd20ff40dd925d181e05dc1998401082210345c48bd9054a25ec3928ee695db128c60c4aa789461fb24f3cb530772279a500c4a31785254e0a7935e8f43163c4a9470b81da1c443858c890dda31dc6c4842b0ea64c643c044a3894631cc3d0486181da1c2c38c8c89084206f43da87530eb631dc1ed82af24aa21823d0c6190f42080a1adc30506b51e862518f6102c2128c8ac8a01181e163c2fc83f515ce2e240bb8717206610443c38c8f107e200c2af845909ba511408081070f412a7e48881d8940305842518a9f252217e45d78bd914022b9a4c6c97b0e22263448d8349134e3a1c57682ae953f2b8c5d685fd25222f54500d2af126527860bc817715ad244e0bc878f1e710bfe45981b505fd17ee97689e08947128c0b089cd0bf6244c9048c9724ba473c37286cd1fe617dc0dd85d30c3207cc80c84e7017a187c46788a10966124430a8fc9069219242338b7e93f7141c00f801928fa3e5a489cc1f02c227342fd8ff30ec20ff42fb85d31776303c2df883d11621af45028aa68d7b473c36c86e50d7a3fca2fdcc1f22b2058425189cd0ba61ec42fd8c0f0b1e513c54d8615105e20cc41881b510da20a445988cf0c3e139c524810b1226221417f8c0492272ebc0a7840f17b210640f8816f035a06ac1c58b4b01062c9c35c813728221d3235ec76f140203922b5c7652815128e0b08c0f139a31d42f7943718ee1d8437691cf09462a7c60484f918de1b1c5d844a38bf2174c3d88a9b180a06d40a8856b122647dc25186bd1169249e1fe85f70e2e249c7ac90330ea627ec1a44a138afe284c3728f589b874e84a55486190c22882553cbaf1513502c60240db801e003406d8f96944705e40bb8a2292c311642ac440b92c22a240a98aa686b7102c1ad4db9821628826c4cc770afe3224076869104212ca60da84f92672071c0a88b289a5b0c1c1cf821d06864b7c8434d1381aa0e7c10e8f3f11ce0a9c488808f04924702688c69522c1334e2f880d507f2334a681ccf902d10eb67a885f1075a079408b81110c6a083c8d7435b872a0d6a594c51907622ca2252c4a50a3133be1c5940699c751945ec4cd39ea207640ac8cd3041e23a48e44cd3820e024409b4ba787320e4c5d3444f889e2fea38fcf611865058638f816119973d845e14a2d842a28b24f0c38f13c11c7e38f911d02c1332604d8136993b013c148471f8e3e29ba64bcb770fd62d62595cb770fce2dca38fc1610c324564595860f083e31e48f487db14761c7c392861c8e2b1c544ff4b2b97862cac0b0425384a60bea56ec39315b9322e1218d891915320e2fb91cf07b2145a49ec00512792ff606a8a3497b741bc5b94bc38c32325c96187f318bd2eee58387eb15cd2dae6898a9e96bb41bc5ae934b16d52e4608691fe86ab0d545a5c39b205916462fe8590802704340094b43802604c451a4b2b821a2b3e38d92a6959b19243a44ab3a0de02fc9ba4a4d812a0a4241bc6cd23a116462c88c908e5306d490183ed106d11be05e80bb14f90fa61778f1724a90cfe3749264830f061c0c0864683db1ecc19f849d0bde06ec796846f08e20394394416182c20fa40f6885a8d9f23a467145a38b4629322efc5df0d9d0096336802491e3001473b403b8cbe00ea0b0c49f02c115a62b48ef48e8b1ba43a2433f83765032196c33f065911560de8454881f103c4784a3b8fda3e3a1b9c373283528d61fd8acc942b) (ReplayFast.packedGroup 6 0x7cc15c84df1fe6473c3ba876f0db2019c357940e89bf137c7f9876118b6305457e8c3917d6054c96d88690b8d137e1fe88448573071411683a305723fcc8e787750ede1b6403386af0c5e4f146b7874a85730714514822d07463fcc90386b9230508b65b78bc505720ea496584df166a31c455a822d20b9137e15c8a2925960ea45e2847198e22cd215cc2b91722071215cd3d109be11c415c8c148aaf042c79b42b9838a29ec2048b9b178a2dbc55a8a01036a27947da887d0bba30ac15c8c3901661bac74144df83e6305457e84df08e1139ea448c4489bf2e6c3018b6f140221ec79394890aae3112238c1c518b615fc42d84e703fe32243cb859f06924f1a198c49528b10c961ec9152864719148378c20838b071460a42bb80320034a2b42b38bee0e020eec40307c210a4159887c838b315c5b7935110ce071415d833103ba3dd419142b3836a0aca191ca7b15462f740da8403072620042d241c58576219c1988a7b03ba0c8c9ea85f3038a3d6c085861509bd07165be832510fa20c423885f327ae07142e5c0b30216172a0e2c1c5029e3f322e5c61521de137e7b68569205511c655181b50b490c8e26f85f30576219c3d98323021611c2191c4210645137e15d8b7d066229ec0ee8aa317ba2e340da83930b4a1f7c50042bb90ce077461585f3057633840c1817d019e4e747bd844d13090aee43381dd185617cc15d84190216185479b849509be060c0be902b019e15a487742bb90ce185c0ee8331185606f453d82bb07ee45143d985f3037a172c2e6810b09be3e1c7438f7b08ee04da15dcab5057610145cd42bba7a217cc214887d10624d2c20c810b1e6e060c0be80cf057630e2159c14f060a0aca2d2caa3176a2e9c5ee814f09fe0c142d24867866207fa421cb7d15462f741c9880188521f7e43e88312696221461045a5856621f222ac3f711863d6402d8f9c864718541914325a7b210a43f48b44864706f424a810b1e6e17344ef8f86857711547bd42b99062525c0e285a505710ab615686df0de220044b88771123d0ab62f9948323f225343bb872505590ade30785f30f6612542388c0b020e033c8778ccd0dbe2ca462342b390ce20c40e481c506460c942d282b705660aea238c60f0be61ecc24a8f6d2056302c6798471019e33344b989710a02401447a46c9908640922f6caaf152110de36f86f10b3d0e063e48f590cd2190a198cb6f26a20e044c3833107c21ecc46881f324e64a14214943110f50cc6198838183e62bf2198c3311e4a0ff44c383310f3e183c06b85f703761ecc1c091450b961734280843687030cc43cf8df30c1e0ff44c380d7083617dc0dd87b30702269c21bcccd0fbd0e060dd85cb0d9217342f682af001e10da198c3fd130e308c20d8b7f239e3fcc5e286df0de21dc4198833d0b3e25ec02d8380930f077461548718b1a53022d5c87b0b5621c22bbc3991e7a13fa0eecc5726a207742bb462f874628a414b457796de2bf40f98ab507723d845cd41dda6a2127c31792851696101c3d986131ec22dbc5e28beb17363ed41fb81dd156a03bc0dd85f7239e3fcc64183d90ee21efc4c386c513121f5c2bb8cf08c5f4d4420d8613154e190c3ed862d0c5e187455a4b4ba6a2076c3388b4a970f230c3ed4b4b893e0c545bf8ab5192a06ec2fb8ff31d122d2a5bfc407188a25f46474a31882e322a514c3fd0bee474c7c0492f90f63c9c6478fbd188922be5f58a31187121167f992070afe28a48f785b101bd1c9e393871b125d16b642288ae8adf15fc2d690310f3a15ba5b5c10700512d763e7936896af014400a4b539e4e4ac25a5d1cf22e63fca5a2d3c917912ca638e87bf12e625c448f4aed854e4722553d3691ec2315c5b783b917352a861cf834492cf0fdc4b34a998bca1502170c2e110f60e4254bc6e90e990e46202839108512a162cf8ce89427180c2ab49e78ee20d2217dc3f70f923d643bb877106f60d243a5868f05f52476202838d060a247450049cf8f923d6433486fd0d82402a469c77102ae06ec3d988d30a0e126c2e649c78b324aca29ac7b3138e14d24c6d34526912586152824505e64fa4106495387f61bcc7d748d383761ecc108877102ae119c35885070916173404989ce919f0a9420b8a96919b3a9475484ab1b350f3e67b83cf1d3d22f60dd83f9100922864eb8ad30c7921863d084b3124e1b1a42dd1cf0dca4ad42fb857f07fa06ec3da841b0b5a284c4c646c786021b1a3d0c301089e456463984b28d8f216c5fd46bd991221843d4461f871e174e4a990c68b5b15fc28b84e78c5a139a2d1d47d2762062a2b7c7970b3e0d2446944f789ee2a140a98aa089ef053c0a88bb289cf1c444bd44e5a0e61912271c30102c22fda199c333105d12ce37d83018c320c042598fa909c6139495b8a3a89cb138c0b0830109663ea43f98c4b0b1e1fcc2e9861914762bfc8e78ff3291222f43348f270b4621ec6658643173e2fbc1c98c6d140205342b78b7289c70c042598fa90fe6174c8ac84e309ca163c2fc8c890f0e1fcc30c8a3b1572221461e84f9269620bc41888b7119e156c30f816f1b72168a272c58f0bf22ae45e59219191a20cc2d1882902164bac25144e382c20c0425987f3189512ce27b84b3124e1394259c4f70d8e473c36685f718ea1af418087eb02c218646298c970b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f0a0aac6190402139c0aa8b7315fe2f0c30c8a3b0bee473c275816b197913ae30c8a3b239e17dc0aa8b731786291c0b5c16b089e1b7c64a851689cf186451d888517861fcc57384e7056e0582273cc050ba22924275943f1075125e06c92bc88db18348f0442b88562de2229cc6b040510ae21589f1171110ae43092c906eb2e243f88ba086271d7418942d585ee0b545d7435d950e12ca17dc28f1ec6509a17bc2f706ba07cc30c87a118e60bec51d433386664ce21aec2f718e63e821a8c78f14890bde1a889cc85ab0d7416a87f105ee0c045dc42d586ea0d7416a87f31796107664485f3140e10ac37587530f023c8c3a642d586ea0d7416a87f30fe22f3430b810b272d0dd61ae87eb17a10d761ae837507ee1f4c17b437f8fde2ae21bacc7319690d764e8835197860fdc95582f686371fc45e742fb87ee1f4a17bc7a1256e12ca16ac51f214e4adc154cbc3054f31f4259424d8fe22aea116c0d90dde365449441c58e3227220dcc5e313c905963ce8797066e05920c9c41b251e28ea0b2c4c51f3e114c24b4115808a2722087c3bf223d0426008800d0325040e03e818a81f7025c0488028808b07140ec804481b704fc7f64045838a0fec3d9804501b606f407d82a50da2042420e8c3724d6222417b811501a2083434a824500f62754087898d0b62520a07ed439037237dc0ce8d2881f709340e280db03e601141fd87b32596221415486ed0e1631dc63a93450b6616c417d80fb074e24e40818165045a0f2416a80c702fe052c10680fd026a11b2116c1bd122e08b4153817e82cb05945f5422d829603f40f84103a26a1f7416882d3079208b207dc2fb26f60a9c07d810285f703449284103854e10642d885b3118e37f408181f081f7106489a82d301a2231c07d42a9849a4b2c15483a726d2011444281c52652036c63f859d06463aaa154c045038a4ca406d81bd07f60c1c20c929d0b924da20b2c7a7248616741918efc81f70c1c19e8165215603ec1bf424d838a011410e80db037a0fec994824d0dda31dc96092bd19521dc494e82a900cd093602281c501b64da44429329043a07cc1fd824d084225a407685570c8631fc3e089731bbe0c2c1ba42a98d5e04d4a61874a845b04c40f840db81b607fa07bc3c90552257a06dc0db01ee0e9c1ae81c50bee31d49b481c501ee3fcc02291cf0bee4cf43709329045a195471d83c912be0632159c3e319410936994821d07f63d643e38c65195216c42dc8771253a3de43ed81578d22019a06dc1c5008a03dc0ff821d01aa265c06d91cf1fe6055c32a86e11c220844474808f049a4702116c16f038a03dc17d8ad881f7006407d40f781ee07fc02281c526d21bb406a89971a2624ac7f940f7856607fa025c5b90b822e1c4874045838a011407b8bfd03fe28d418d804b16860a941fd81bd0da2042420e8c370e1e0bdc7a4896112a6223a07bc04526d2471c0e24045982a2f1402281c501ee4ad463b8c750ec217bc4578ab481ef01141d18399038a08b407b935115fa25a42f781c502ce2aa40ff842112d232241a8810b0aae15ec47e43518b3a3884191d28b06a103de07b822d83e62bf40e281f3008a0e8c1169351239e3fcc37080e507323254309872306461f5c300878712662faa1e8c6f30eea3caa191c18d15b22f945ca8ca505b908b68e781c5008a07cc06a8997141a3dbc5cb85f707460e641fd86f326a23fcc903878101be3fcc2fb81c503e606ec17d861315b216741168fc90fae396472a84cd0a9d0bee37989710c1a11942c385c30a0225cc985422d95b216741a88e54808b08b417d81c50dda0fec57e84190216155c0c1817d041a0b4c16a8137008a23a217dc22d01ee4ad40e2422d96ba08b460a42b3838a0fec159422d845a30ac5e28b9b15fa10140f9899b156908b62038c5b178a24bc27f41d981b21bdc2f990ee838b071411683f72556076215fc1510bba341a0ecc1d916dd092e2ff891283b330540ec824b08120afc9428c2b03e63ed455a42bf8496076411683f7038a1ecc0f9937b18562ad483780bf057e330c084925505de1b643a442bf906622cc417822d110a30e40a885e1036a1ec41fb81c5188a16742ff84f90b1a47dc17f88750ec212443e38615239a380c6df424b845a07640e2824b18b60fdc07685ad0e221af2125c22d038a15bc62d41d9982a08b40e281d9250a092c15f8beb110a0c8a15fc2bf17363d8462d42bfa4e60f8416d8a01108621ec7da8f271522299c2f692db0b5a2ada125c1d9049617dc11681c51736043417d424b838a4a1412582db0f9e108c8e786d90d9a08b47f987710eee0a6c0dd83f70f66280443e885d057e02cc4cb8e1110a20f6c15780171ede15143e78ad90f4e484472c424b838a249c62d41d983fe076411681c51fe61dc45cd810d0e4d07660ff81c5045a3fcc8e787770ee20d240ec92cb0a8a2bf4500887b1e4e139a0ecc5f707ee0e7c12586af051e0a541e8813503b1151632491fd0a8a1b722bfc7d11ce910ae375857f255610ac1de87110fb21a2c3a145c7877e3c822d2c3ed1565167e3068c0b019d11c683993ac86472ad4191882f1e4e4b6c57e42b98d5e26ea116cb6f178a305415c822d08e1137e20781790b1a17ea238cbeb0732077455a42b996de08b451482b9178a4a141d1847085732f140e2822d0746) (ReplayFast.packedGroup 6 0x12c30c80f70ba227240b587eb18a605940b587eb01ee012c0b08c5282d703dc30c85d11392012c607843702cb17cc3d993cd092a11b42cf40f7809618641008a3b02ca1fcc625822102d603dc5e5416b82ca08043f98619147608845438b730096312c7de8bef071a05ac0ee8ab882d708040b287f30096312c7de8bef071a0c1430c8a3b04422a1c5b983e103e60ff47f982e118461d842fe94031f7503de15680f682cb05ac0258165175d05ae025820102d63ef4116824d05c217f45ec8a9b128e3eea126c619040228ec11085f3062a012c0b58c890f36093425887c521d205b4198424d8de21b7c4b8422d84420804025816b0f6a2342110c201060105ae0b58c0c8403012c10087f1044208b42a28165178108b618d82a918a10886110851f10c1088610083df062a1fc40258c5118f23ef41ba8bf1080a0e341c0822116ea0a6c500887b045a0adc4a78b52845b080402587f118a20c547de8bf1071a0e041108b7503e60774126422198d2114c11689290442257a1c0c2010fe2012c0b08c508403012c1c083e70a8a08021c0c04b0702147c27143818096303c7de8bd90b1e093490c882f1e4e33d41c0458f886e012c6078fbd17b21ed40dd81f3056e16444068c04886f012c27143e78636303c154cc7901ed08065d681659ec203da025c619009617447b0804b02ca17e41f382010c1a1fcc3f38a9b0bae0aa42598b8b176217cc543858f191a321c595873d15d60a6c2e58498855305941f3860d0fe62a6c2eb8201009617e41808b890b1e2ebc15485f3150e32346438bd916b21cf4170829b09323224059843721dd183602581650c1a2ae42eb8201173e28445e5460d809630622fac3bf29290f9e3f6804b809617d4307861f0c1e17d41f3861302ca1fac55e86fb0bde31d464b87eb0c5e1dbc30686cd0692405438a8ba28c5f1f243e283bd07821b348f990151745183e309816507ce1fac55e8bd10bea1524621945d0c1d184e2fa81650c261e8430fc5ef0dd61f142248f1901ca1ab43a64613975e059454d85f5180a163c307ca770ec2281c3d045a1883a1682306c76f0eea2b322d6c5ad183d17d61f389cc883b053c0a98a9486370c6c5d743e787ce05948ad43e782ca0e0430c87a1083a07fa1c0cc73056d0aa60bc861e82cb0f9c30c85d1055208041f381651fe60ff42fb85490c324adc1c082e1060206345c183a30b1e05dc6118fa71ca90f9e0b28c7d0966249c0b2c7ed0c322724154886101ae07cc1ba82b7082208042fa8c8f1e4e21ec0b287f109fe2f3a0b2c2b70822323c41e88b102ee15245d78b5905360f9c3068fbf0b7a183c20d81650fb5183e5d782b7036e06345ec8b8307460c149c4460d975e2d7c6038a8885533d84154456b916215aa154c6190552272207fc0ff157917ee509882e8beb3c7411645ed882e47722edc0c716d507160e28a3a849b093454d45ad8a92338a216c3f90b59041630a842c811f041404745d58bba4cd220ed2c908390c8ea1b83228ad7176c2b541878832061a2e8cbc326d1155e203855682e703440b9446d820e11b22e4c1bf119d080618a820081ef0c5407b431382920c4a063c0c715d916e64ec81668b63183445c45ad83763b9a2c5c613147d15c60df89a48adf162c3eb442d837a10b200dc7b7003515a6a208ed48a3f1c5c28f4557882a10445c54545a51e0ef4365451f8dd61d2217bc80f0ad23e1a129cf951e3d042608494931ed203aa07fc78f152502c62fb91cf0db2145a025c04b062a08040588861060102c630c8a871392270451d404b8096218402592c9062a080430c89c11391012e05886c701620c5410083f7096603fc183841f009641c464187a081ff02c42598161062a08043d08c8320f2370a058c61914760c5410083f70f9617cc36f851701fe02c417b80d717863e5c392810504a50bde17b915889330fb49ba949681ff186417b8202819306340ad40b1855603fc24c80c90161023e0478245010113ae6f58eca89cf16cc8dd44e180e2027222ac6b10d6e019a227c1bd270505ce15283f302e510ae15590f2876f18c431687ac867f32ec69c42d58f6a184c2704201867e03dc21582d5040218640ff844f10c24b242c78619076e053463687f10c3227240c98b6084031154100886088ab113c208886125923014684878708a90ede1fa83b688ab186481989c8889f139c430433f8fda2f0c16a861903fe0fdc07b82d5037617dc1708ff3239e1ddc3b8833f0836451470186c5132e25ec19e8454867f1524442818d067d0c06180844e867f15240bb8619286e167472142e195fe1fcc57341e38dce1d3207bc0f70602078c07b8c2683c703dc0b041558e2e40cc64a87490f2a150a07bc0f702aa078c3f892c918a1078e60780f789d60554215851f259218644e48fbd01ee078c3f88a7f17e23fdc38b9033251e325407787870f2a0f2419b82e1257e1d0c59f86b512e1078e30c92c9139210442fe85d515362d647fb871720664a3c64a80ef0f2a0f2419b81e3257e1d0c41e8971106219949b3949681ef0fcc50a919f01b20cfc07b451fa59218644e4860f0f6a17d40dd8ff70e2e40cc2b890e089d7055416a84e7a5920ada229c3c9077a467c50a42b795ce1fc458242018c32114c0ff415588560b540aa8c4b02d71fcc607415582aa058430c8a3b056e)) (q (ReplayFast.packedGroup 6 0x1dbc3ba87130dba045c08d83e903d6083c1ed899728fa45a20c2c81f08a20b820bfc81f137622744f8881f13a2184417089c90f6617dc48c846502fe104c0c383a90d72122c58a8635181613443a5417f830a447423289f10bee1ecc0de81e50aca4a9c24e817f162a122c76b91ce830f207c4f882e1223a119444e89c912321f9c4e885490826045c0c393ab09161ae412d8cc11d4a3a9c66285451a8a3a3c9dd808b0f5644f473187190e4e40f448e8846830f104c40f89f105c2272488e85f707fa1ecc08f89d10c2206f458a863526de140c60585b1093613447f983170ea610640c387810e8a15c2209c9f108ca27242fb83fd0826230c953418588ca27c42fb83fd103e047c9598487162a1ae49c9936f030a4b6244ec9f1113a1ed43d989c89423047c46c8d2293e34b5440fc31b13ca28ec40f89c893cb011418d49d193a22766022885c93a328ec639811510b926f637889bc939b1cb417049bb98e60b821e7c3f305a60f3c167476d873e1db245cc72d117126de2c781f9153525fe5fa892715c22eac4bf8bfe92732b0c1f184350fd224e41058b40936b31444cc8c40934b29b43f48a7493371fa45a0498d8fd22c224c4c7ef1861261e1ce8c188e5f1cbc4c38f030e763c024c3c72f130e1cd477f49878e621cba4c2c05912f7457c27749718f6a0f9a4b0c7e91579257e49c8b2692b70d2c18383a692a71fa455f494f874e3fc41d4454f8a9e3bc2422d131069619ac422494da60e41ea4a5cad7151e2dec5e9841100962f524a3c39d072a2f6249eceeb1dee12ac6d94939873a0e4c58f492f874e0d0a495c7e1181124a654d804b181d249e5c0841115c1247e1ae8b0092272bfc3f78b0485af0fec37082d6921f38c4a4448fd87c626da47cc11f11eb296c45c8a5b0f1707e455c443da91220fc4018829107a22c40bb860109f2163479c85d90a32156463681ab0f1610f41ce8fdc91d30fcc69648d189f6140c0b448cf8bd23432463c8c727ba00a245cc045147522be67185ad182522263f48ba290df163443745aba63a078216ec17502d616ac16e486f8732054c63648698ec249da433c4e9147918ee2f3863b208921862f391468d93104407986c924610f561ea8dff1cae068469d43d587aa38940ca8d5e87ab066c0cb8d30867f0f5419f81a7034a349a1eacd351caa068c6fc43c382ee05e456d40b7800e02dc1ea83c300561b3491a45159a5214546a3485d82ba0c6a3f3c58f0fce0e641c0815d0636216e02281930229214635c8294909f1994335874c908b014422b470f87924a3a11cc70f04721f2a421c6bb1faa4c8a41dc4d70e950efe1df9308809718040bb894a808b012c022480d809626d2400c04b11f11fd6025895a8fe7012c42747f1809629423f6c04b15b11fae02593d88fcf012c94247e380962df23efc04b229913be02584ee8fb7012c62c47d9809630aa27ac04b09e913ce02584f28fa7012c3fa45938096164a3e5c04b17ad1f1e0258bea8f83012c5f647b9809630023d7c04b18711eb60258c3a8f43012c622479d809628923cdc04b178d1e5e0258bc88f2b012c5aa475d80962dba393c04b162d1c960258b1c8e33012c592471580962ad2388c04b166d13b602584ec8e1f012c5c2470b8096315a37dc04b182d1bde0258c2c8d97012c5ce46c780962dc2362c39302ea101c079886e8d7b28ec8f583e68d5f01f4037848a8cab2ebc5e787ef179518be08681fa8bf31234307848a845b08b49f6860d0bf2275c1fc82a502362cc40fd461f957618663f28abc8c1f166c898422d93ae029430781bb07f218642fe8faf045918669fa83e68c1f275c098860e8c273d841f3437f86fe2aea307c9d7023607ea097c0a5025e4f7a306c71b27d917f636686e9005608b22fcc2a527f23d0a2f9c3c90705175e57487e115c9174660887e11819172e3db87b900cd167e0bb88708b233a6c6a882691d5d05ee11c817b1c6515861de8e2c899f133c2b04115809604522c7c04b182915166a28ea9024e366a28fc1251bc9138e7c48a0089670fe447489ed059d12c60258b3488db29c4582445380962e6a21bc04b15f90e36025838c87cf0f9c21b87ef0fca317a21bcc190fc2307a1f3cc5d18c21fa460e43b38c0e17321cbc1251a7d0e3663a94248703012c5e2415d809605721bdc7e518850dd650b850686bb1fbc3f28b0286a30d44530433180964a9218dc04b14b10c06202926124610b86025942485a31d5428342b7945a28da156c09305210a9e05d8c32849b0fe40dd824c845b0a9420b89a706f608b2126cd930e3608b61528417134e3d1c128893d0a860b42110c153029e2ab20f1c14302d1012e0f1804b178507f61cc83b2809708b40f182a703c612cc110804b0c324a8c0fe42218442078c1ae822d83c627320b5c38d02d508860f1822117461fac5c4422183c618644e482a703c6325c110822d0bae480c4178f271bb212cc30c89c900964aac50385f3049a0f0c3f58ae70c2a0aa69b6877a849b18644e492ab078617cc503804b26da1dec30a8b06845b2a6c3f58abc81ff03fc558422183c612cc110804b0c3231f4102422183c6012c3f1420180de062a0f1c2010c3228ec0f192b700960812100cc7303c7012c53741dd87be0e5c214416b87be4e9a0b2c7b10f5e31820b0c6b503c503de09980608097) (ReplayFast.packedGroup 6 0x174e1fd85b10f921d840ec85d312fe1afe3f48c428ba7174c35f8a770732303a35fcbaf0fd22f422e9c5dd2982174c1f18bae8cab04cc2ed8013293e089c02286070b620fec3d984d709a2122c2e68e090d1214145f0450d808a04cc11386070b620fec31287c90b1214344e3862b8716076402291b5185e07dc47c85e10c56174c5e58779187a05449af820c8c5701148da862b02ee312a315c045236a2bfa286c04503b246d461781330026089c28688cc8a7b2b940bb8c0c8a1b16c41fd8f590dc201148da850d1796145c29a86b1221d14d64c38b38832f065c0cf819b1a5d14965e5850d87323062184c5572865083661788f91bf630620c0c4ad1dd1023e1108a8c802716c41fd8f5900261b8411380450c0e07e42d883fb0c4a1f2409a81310a66059c29a851680270b341638227008a04d4098808f141e01140fb83fb0b621f243038625041a1bcc1fd92070302004c9d44181861218e40c086dd298624ba106c04503ee0fec2d887c90c0e1894366802b0dc2275428b801b0b321d543ab814b0d9a00ac02281f907f61ecc0c680131e9e0da41488e9906aa039616f8e0c811f16c40228131026a0fec3e482cd0dc2031c106862b0a4a039437083fb0b621f2429e804503ee1bcc8da811f056211a490384dd09161aec130808f203a082c018c3a3170606342868e6300623512047c9d7031a023a29ec5b10a2e1496234852480271bcc3708045236a11e44218f8709ba11543ab814b031a082c0098ed68a6b119c292d3230d12122a113c04503b2149437990008063089c018907c8a4b0fec02281d90b621f34a4587790b36149429a809b026a14f41694535808a181c1fd81d90f9a522c35f85250b361de42d8848d0caa041c21c81310a6a0b4c358853c8d7f1dbc337846700ce14d4234923e8cab123426e91430d1214d2315c0fb138d18462d885e910b910ce8e784328c1b1cb40f445b39c921ccc72245a788ca121a02bc4ed1002229c00080568b4b38746e787f51c45157e42784568abb1634602450d9ab239440ca8e1c8a17297c53087e51491131e4a3895e85830cd44b141c583ee01140e24183927a36b42548db0820b1eec1988419020a006400681830c8d041608284950dd60ff49bb85f7037a21743d982c10c22302c7e480cd26b61e02160c85d07fa4ddc87492070f760cc495b90b907fa4ddc20c85f7037a1ecc22782c103e217347e48507028605244cb924107b60e241758e84858316ec16080cd039a4452160c6eb253d041637587bb066204140c1817d019a3a0a082c7bb0662106479b82c10f660412252c55f0b4e1572235c3a3051d111e1fa8a9e88673d6c0b343d787c202f4500888110be20dc8e743b787c60e521d8cfb5076a1692154d1b50dd6131c50385e90c0e0aa21cdc58d02a24d8c99c439582f20e4c438426b8b6652e212fc39b072a2e920c7d1cf214622720b2c18f02ca3eb49f1418f86da01ec13f929905b2059487a90a082cb0db40b28f5f1ec20db4135818f03ee06320c7c26b0c0e26fc0b2807b016e0b647d6848f04d60ec47aa836d01ba097c85d90470bd6063c6ef8d8f27ce400c69182d3076e28bc1a88ee284bf059416c8fad091e0ec41b68f5f0d3601ec3358585031e06346c7814704be0ecc23543b186da3d7c7d690be84d705941b68f5f1f5a42fc0f4c70b05c2077645c831a82cb3eb40b2848c83731d2c38541659f5a0db403d827f25fa4bc44ca818d16ca4a640df8147086607dc24388b9008a1c2c368874707ae1dcc0f484b4827b09ac130890b1c0e3a42051c5e1116220c499c81510b1a13e41d884a510e5021e5af8447101a021c62081b90ffa19545c98f3506f5021e5af84470732101c1ef81b7101a1d943b1876702a628243ce8ba11e6a0594630860303ba2fc418292db192205d49bc8933107a20fc285850d027a0214043878d0fee21cc05186bf0c5507762238765101a2d7c3ce8ba11e6a31844378c510732101c0ee877f22510776793887b19ca07745ba860d167d1e7620380f309fe0b7443d8bf11e4e44a49488c608eff03bc56746558fca310c16e8fbd17c506e662081b90ca90fae1bd8c40837320342238c4107d63cd45c981b90efe07d43ce41b9901a3cd45c9844718822d7c20281b88f3b2d7c2368399060119561bd8b5e888f19545e7880d0f3a07d40fc8b5f08da29043de84468f3b2a2c5e78bbd101a181c32a8b5f088e1e749488b8314151ef67b0929116f21b145d4479d881210145e891ef16f11e565e58c5d0eca30f23a2ce6f0f7a39ca1f7c3e507de1e52198c7450fb60114198879d040a011495b901886631f6c475858f008a23541018045256e0cc43e348eb913a1f6a46ac15d07010cc608b8299066221e244ec0450409211e05783da8e8b1d1446a45a18b422cfa40fc63111d51eae2e588ee8eeb0e041cd84b08e8b01143ed4731829e05445df461b9db61cc476e45b18bd201122d0cb2d0eca2c622b2cead1d4e1fd46f2441d95e24fac0c543b38bce12541d94413822e0a621f4c0390956049c8a7436f8f6625c20f6ca5b03da292218ccda31ae206646c043178b42107454141ed8fd229820c3c291052e0dbc56341858f923d6400d8ad082ff0fe418c411782fe06f40c28e4b093a27c40f6861b07fa1ecc2f88f2d113a207c08f89d10c220b847f98c751236))) (q (q (ReplayFast.packedGroup 6 0x14c239800904f211dc4e181d509d606940d38d29011e086e0e690631242112488780e883ab07bc08f81d483df00140298ffb08e6002413c84771a4633f42a281ef0a6e083e29390ca83df014c7fd8477023e11cc004827919fa023c0f281ef20223e9419641d5800a014c7fd8473001209e4339847700fe086c052802908ae3ffc0ea820f044d09de0cb833e843701fc02980a5005200147fd8473001209e423b84bd0436089e0cb833f043f051c865421b814a19cc84289450892087482140859076122a018c479006101de524805587322902018c59b12323fcc8e781f503f217a479186210b121ecc2cc8485043e086c35880310dfa45cc31f86c313f61732018c1f9239e1b347f981f507fa17a437089d50a2e1d543ab803111060a945698185082e0e8c5c1818d03da15140e680550296091457d403b88c234d2018c5e9239e1b8428b82b104c207e414c81f507fa00ec03b94b3143600c44f181ec80ef07e42f491cf0dc2145c0fa814d19da1374395820b126e2e0c2009433144d00ee2f491cf0dc2145c13081f507fa07e411382b70bd23fcc8e789d51f921b8430e8517056224640fa83fd03f209dc0e682c7030a00ec26e872b04160e8c5c1818d0a3e0bf201dc29909a2232c80687d700ee108c1a7803b1d92413470581951c7100ee042803b1d261a1486d88531f0a399c10b8eb68077413434185551c6e37d422f8e290076224a113c2b112323fcc8e783fd044e0ade1668277a96608a66768d22844f0984113924b1a8e352c69e8d45064213a4292422784c20a341d1834f1a8241346a4421b9faa1aec8a58325122a481c3eb82b1267a0c5411381ed0116351c6a08d3d1a9239f410d4227964e2d043f48b38843f3fcc3b091cf0dda1b6435687410d7202c430e87d707520d5414c821f14563ad475385450aaa4ec4a3e818b1c75087e1d483551a8a022c8f38eb51d621f4415b8a42842323e46178bcb0a4a17848c494a283b31cdc758417382a23012068c33f018f319c0cc819d1a5502563b7923a811f1be40d3819b1c85015614682cd07a9011634d868f0915009e0fb804480271ecc2d8801300220344006800702e6031c04a8137008a181c10f8625044e16243b0822907f60b3c1e4893714f20b5c0ec81f703f246d42cc8055087611fc0c38a4d052e4cbc1c5862b004e023c35f82110a3a10f445a8839269508460a8815315160e7c07f408f936e30140a8808e80ab015424581670d620842114c01301a2031c10f8095008a181c2d883fb045201543e485b1008a14cc3124229808a181c2d881730a5e18920b9c3fb0b621f22063c0c702e60e2c00980d107f609dc0298051059e239c1aa40c782e60d54009800d07f6031c91381730716011406891b504520b3c1df84c7129a43f213bc01301a209dc0b9838b09160d5411483bf05ae119c4b6427782e60e2c0098f4506a905ce009809702e5089e86584cf0a420b420b9c173002616c41fd8f590de6011430386250f92031c0fb81f9236a283c2cc88490b12034400682270bb611fc9138fd50d76452c90387d7070a08a42b78055029a023c3f483e318a6310c1ca8bf2844f23e46258c3d15fe132460c41738026034409b80450c0e16c4312858907f61f240fb800d000e00443d983a9074e0cec19e88850ee2082c02a847f0b32212431585070b9a13442d98173041b2b9c3f48b0682e705dc07dc3af181d031e06881731e860a949e08a4a811f303c573855d0611004e02286070b621894009808f026e026c06380fb008a07dc0fc91b50b620fec2cc847b0b363d643e48f8709ba1b84461820d13aa145c3ab81671f360ea40a582cf031a0a94105932f21f908361fd85b1008a004c04787c90ec204dc23d84dd1f0e166c24285990b12026c06380fb0122076404181f7044e07e48da811f240e1a543918ccf057e0e2c84d87fb029605bc0d78825104e20ac79388311162216413b88f9187a05441064277868209dc4d286dd02a22c9ca448ac084ef3a5c39f8ec504ee369475e84ab0fbd0d0628683411d2d14364d286dd164e17546368ac0857f0fec2d880450026023c2cd813708f6137434a88c3090a162404d81d9010607e48da82bf029a1f741c284c70362209c41885db04190afe02291b503f2004c04781370136121423d84dd0b361c8c286811f057e30f429a81510b4a387a15fc0c70026023c09b809107f616c402287c90b36481c667949f1eb20d0c165840108f646d40fc81f70136166424284dd0e4614343b087630bb60e746028c0f057e2b9a2edcead0e7e3aa22e9c505005114362b788f886831cfc70b42f785ee1c84407408f8266176c009949f044e16c41fd87b3011e122c865850508ce27547ac408f8266089c02289c707f616c402287c90ba6181c047868b0caa1f5c34786370c72143409981f703f211541a089a50ec71b7449c8b2686831d8c1a087371ce2354c1328e9c86833b0c1a087371aa6386c0d08eb08ec7008c7618d0a8dbb2c8c3f48b328da3011430385b10c49174e04780450b620fec3e48a0f240d15be4b089b6811f004c704850d0caa011409985db021a07dca4f82270c0e07e42d883fb0f662f8431f85050622271c86584890b12166c28b856f02ce052c0b785d30da2023c3f483168da301140ec81f9087b047c5528aab156226dc534843d1579) (ReplayFast.packedGroup 6 0x12ec6c5842b0972057425e84cf1ce243dc44a889f09da127c3ba843d1cc638ac04583a506e226442bf8710899f11e473386b908fe39941fd8ddb097a00cc02f87411cde195c254905e897b19fc3438e71195e397a215c72d057e10ac737867f1ff912ee396812707d2189c21544b98c42188c23c8e670b3211fc73283fb1bb61acc3568cab026212e471588cb03ca1c6c0c681fb1e2e262c3a4824d00621c0225cc131195610f48a386eb0db612e406e81630aaa39d225bc1cd276910f647d83be88571cb42798fdf21ed0fee396805f024a0afc2798e6f114a1d047e88e710cfe117a1dfc1951c010ebe1b48328872f264c1cb8eed0aaa3bf21cbc54d0a9d04261cb85d10fd204221cbcc551342304a1cac5e70c76451c23988fe8723180c4ae4379831a212477c8ca686ef381c89d924910d50dae7348061072e37721a0c59908ca3e0a00dcfc9126a006a19fc59913ed0cb6246852f09150c86258858f08a61f1c1c884371e521e82187c437086a1e8217fc89908bd055e3a9815682db1a440b6414f957230645e58c4b029e31b2176cb410fca2cfa175c3e310cd0b5e4ea82d283fb0f7c0fe42d18832231a164c61124f90aa663e82a8857f00cc3f8419781362142063c197018d02562f78094856f184428b42778f7e08d2125c57513b508d646789d8844f07dc45c421f92ce276210dc61111a5083e2ec82fe83bb0f7c2bb41d58b96337a0b1c5cb1259056e61987e5186104365d187e51741042e1ce839907262c3a07dc0fb189504264d08c4c82033aa4757873b1d59035e385840d18320e4c06b8c5d07ca04043da81091572042c5cf86c514b604345b9843514163ed46258c3d12ca30ba086cc1901ae04040858109157204345e581d502b620c40b141d5973e1c2c3048c19069e3dac1d392811671058e62e83e5072610347c8415b843a31742f1870b0c121ed49a5946f1e6630f4059814d293e0f3c3c284950a56411a085cf610201042660c810102121c2c36281f914b504267b08b9e82030f9c06bc10b01ae317c96d883f1006221461e824b1896040408440d782160fdc60c83930e16103406b888514b630f4505878a821730645e5810b18be04367b082dd173d042e5e58c19081a25f496d410985121c2a06bc0d70e1504062cc870a81af220c3628b9e81933d6482887c4818b1664246408f8cce27a2004c67300a60324062808f000a083c004827908ae3fec23b813708e6126c67e81cd203e181c30a81fe819300140298ffb011e1a6c23b820f026e11cc03f89c301ae033c25f84bd021a03242dd81470a720b5a064c4d32119031600280531ff6023c339869b08ee083c09b80c51ebe11cc004807f1386019c0648101019e12f428285cd09a612fc086410184f2014c339845702023fa432c8e851f460de40b180d0820319cc029845709fa001416188f1059224ec7a7884d01a1032634d867300ce014c7fd808f08ee083c09b80c51ebe11cc03f89c30b8616d42de84b7015200a426680c90e8e087c312870a819319cc0298457143603247d1815a81930c3c339805308ae24ec32c884d046a44541bb82ca818b19cc029800503aa023c08581dd08ae0024121827908ee01fc10781c5026e286c16684650202032406241019ff611dc09b81c508ae090c239807f0212056c080860703fd083e0ea820f063507767fd847700fe12fc09b842b063600a430384b50a0a25dc834410b83aa042c10781dc82c7014c3398005065a073411a8163059233e2107c6070ce6014c80184730c49042e339805303aa023c2398477021604dc168831a8217042c002867300a6270c7fd800904f2083c17982ed08e611dc03f80d1065a08d41648cf913da058a0c4c5050e41042e002867300a6270c7fd80090486083c2698189021642342b989de821700140298ffb03aa023c23b813709ce042a0c4c67300a6270c7fd800903aa023c121820f05e60bb423b807f031243e452d4189800a071409b8f7103120f6c00f82c921c9083e2398747043e0b44385410d843e086a080c029019e06240548457203e0342047c08f0ce6014c0028ffb03aa0bd408082eb041e44c4856869b021a019a10fd009044e186a086c63d021a1414085c3b30635040604782f1041e44c400280531ff619cc34d847724be12ec08d90cb149618f42828149056e23bc7f483f503f5023e107808f24be0014339805313863fec00482792262087c13b84730d3601fc26a90cb057e04040858029056e3fa449882d78c4a07fa15fc0531386002413c81d5041e44c410f827709aa11cc312831a811f0014339805313863fec0048279041e44c410f827708e61a6c23b807f011e432c87780a5026200a4a0f82b703ea0daa13bc47308ee179c25d808f89ae1d1c385808f0e5d087e7af820f00a63fec239800904f211dc15f8cfd00a619cc002813f002a02ac7a7832d22f608d2107c00500a63fec13b820f08e6002413c847701a200140298ffb04ee087c7fd807f005239e405684fb0af109de004827908ee11cc29b85e50be20b5c068c27701a10b5e0f281fe85a3400c85d42bf85e20ddc7af42b78a0a135c4e94227a0121cd439d8ede84371d1c834870a83df3aa428f8d4483ab047c0298473001209e423b89c303de075410d8cfc83ab0754239800904f211dc6a28eab033a38ea0eac1ef023e)) (q (ReplayFast.packedGroup 6 0x398c2a4806100da00047358981262e3804130828b21d639b202bc0011cd61534733847d1cda11dc73286510086398c89190f51cbe19f42a48e6900c2449403681710d42362c46d93171e5e09840bc834c80871524030806d1cd2000473589af1956015c733847d08ee135c7368e651ce2449432881a50cee05c43508e011b16237c02180a5113e00a40a190cb09da075c24f93de80af0004735854b0a9a39d4715820704c209041be80571cbe2154035868705fd09060008e6b0a9a38ac2a4908900c1081e0008e6b0a9a38ac2a4806116ca39e20ffc33d1ce505760008e6b0a9215340ae8059800239ac2a5854d00b239d20aed2f51c55015e1a7837d00ad05161358a6a81e33f7c279405986e238aa02bd0231cbd00061408e6d1cd21cfc0008d3d02ba39a41408e6d00ae376c09280590fea399c2398e650ca200cc078807f09e622b4455881111c609b41309077040e39d2078cd3d050239b472f91ad0cfa159a02bc0011a7a39a41408e6d00ae399c23980f11cca362c32883e880af0a04736800100ae46b41308caf02ba49bc7728d3d1cd2017c22f84b9112903c6000828100ae46b469e815d01e216647348e6d08e6363c7328e2b006610f424f8fcb0d5613b202bc0011a7a05740788599050239b402b8e5f03fe362c0a28e6708e6363c0e28e651c5600cc21e849f128505160ff8d8b00ae397c0008d3d02ba03c42cd8e69050239b422c867b00be122c92f8e6f0c9a1a9482a88db028a39c20ffc0571cbe000469e815d1cd20a047368127005a295473284731cce19ec02f90b5011a39c44048145995e0bd46bf8fd1030e0db4231942d1ce9015e0008d3d1cd20a04736805d00ae362c093802d011a0e1c47186a880af000469e805d050239b433e80f10b32015c73384731cca194401986a51286236c471849f1e5e0e1c21e84cb011a38ac16d811f1195015e00082811a7a0174736867d01e2166c22c848b24be39bc32690570d49000607885991cd20a04736848108f601847328e6700da194433d8057000239a4140912480af0a04736847b1cce19ec078859900c212047328e6904c227d46c584ab1fc6221c7e88057195e05120aec0f10b3239a41408e6d02ba120423d80611cca399c0ff8261047627d46578d8b1962326a0ffc2811cda057423d8e670cf61204732865101e21664030806d1cd21cfc000c52d0d4a362c46e804113ea02947ab8029000242520aece6301e216642cd8e69050239b469e829704ea05746ed8125145606840cd81f7026e380471584b71df1057669e80f10b3206840cd8e0106a638aa09dccb1100103c60ae83fb1cca03c4733847b1a7a00cc1408e6d0ca239a409d88dd1eae3f8c7e584451b16127c284847b1a7a10f4715856d0b39071633b81b989ae39c209dc15d027603c473382811cda0fec73286511cd2135c65894491ce1057609d83fb1cca03c4733847b1a7a00cc1408e6d0ca239a46ed826d10163d5c2228509209104ee0788e6708f634f41fd8e69050239b413091ad04ea01147e38e6322c238ac09d8ddb024a0c6c09b81c503fe07341df413b9cd232bc65881b881e30fec7328e690502116424580f100c204ec0ae89f51b15057609d82811cda12ac0ae8caf00af32c402b415d850239b47f188871fa219ec0a2ce5f00d6117a09dc06d050239b433d82610136026418d813b02ba23747ab8fe31b160294014845f00033f8c6c58261135e32ac000806900d61e0c7e58e2b1cbe39bc24f8145025e41041fc82c71e9e0f6c0f5818c82bb098414090271cd904ee33d8651112622647ab88e30d4a13a42ce8509087d03c61fd828108b2122c7328e6d0a9203c4130809b063604ec33d845a82770a04736867b0ca2226447189cd0d4903c62cb854907f60a0422c848b1cda19ec7328e6909a6376c0328a5d2226224c44d8d8b10ae010426a8e5f09ce082418d809d16ca057403781690eea38ac7008e63007a04ec1d287f9069e03c412044e787f60a0422c848b0a9239947348e6d09a6376c0329113026a362a26ace6d09c2047c30687f489a715241408e6d0cf627d46c58fe3110e10ae7e8845a87f70fec3f38e6287f7120469e84731cce0a0473683fb0b2e10ac26984d505220bd46bf818706da0e7c71581951c020144468864089ab0a0465791ad0961134e69e8e691bb6049418d87f5026e1cec92f8e6e8857120469e84731cce017c1408e6d0cf615242318895113e165c7348cb10e161d1c279925f024e362a1fdc4811a7a11cc7338e69050239b42ce85310a5e3804739802f032a193c71583fb03d21d2c3f98d1123590fee69e805f1cda19ec1308291129241541b68ddb1afe39c2140c281090a34f2140ce6908f2399c1fd842b0b32134c34186871cea397c1408e630342066c70088c91c55134e23c8e67085616641fd86b10d6e098423f8e650066017c4a48ddb08be224c44a889b1eae227c42b8811011a047c0938d8b0c461884269849f087a38ac46582db103208f472f44d39956110c27686570cb61cdc7378e731ce21b0403384d11f91133e341845e89773f7c27743fb87f611e4733847f1cca10ac31184bb0cc2198c7918e6f0e8a1cf415f808b167512ee7ea86bb1ce219d434587371cea1a3487b87d1112a2cf425cc89f011613ca215c1e907f711e4733847f1cca1cb435c83fb1bb6) (q (ReplayFast.packedGroup 6 0x3de30c8a9a81eb106c94781e881e306fc9fe40a7823618ba04fc6090f6a179c0de84950b9a03b4644856309ae1a443ac87a903ee179c0fa86430222162c2cd844b23ae451c00886e301c50226152841710ee340a03ecc7303d101be2cc904680d313fc21483e50f35017612482ac80b3073406840578c7a0ecc0c4899c808f097c58d838f162100b61768b26802b279c11a40038eb61e8a000c0471a7a000c7158001033a39aa001c0470002000c24480011cd6011c69e80031cca26bc655807d1cd2068c0d38e011cc600b46c584ab024e0052016c13f0092248401480a706520ebc4484015808e34f40008e6b000639940d38e6302ca397c0d18e011cd201f401980151f260d3c1b884ef1cea229c45286851eae23cc22084430b1a42ba00ac04700024acc001c003008e34f473480011cd6049c0928d8b1bb62604037400380ae39b423a8e67002a011c69e805f000239ac0d181a71c02398c0b28e5f0d0e00b444d800310221424034808c805b011c87b8d3c8007011c69e80011cd6069c731802d1cea0dc40d18e01027e017c44a88971136206c46088110b2602342a48003031a39e40ed80f51bb500b60008e6b008e34f40d18e01063a420c2a5802d112e362c46090630a12164a00ac0571cda19940238d3d000239ac130801508ea399c0d181a701163804731805102ca115c72f85090d0e016483d8e752106152c44b88c10b2501660238d3d00be39a439680f108bd005624f826100ae39b40238d3d08ea11342248e671cd204ec72f82690d0e398c00a90991ce900560238d3d000239ac84181a3011602244498e01130a204c06d90631bb6070c6c58015013e030202bc0470d3e015c09d91ac80af03e409e805701ee236c4718f2f00b2017207bc69f01ee1aa209ec04700021a7c33e86791cbe39d40b282971eed01660238d3d089200bc01680591c0101761c380f900ae017472f813b808e34f40008e6b034e0594731405d808e34f40008e6b089201740d184cb21b6023470082db069e036c0e68a1080af015c07cc69f008e00042474057808e34f40008e6b00ae2134037c1a31c01015e0238d3d000239ac739864f00ae069c731405780ae399c03e80471a7a0004735869f02ca397c8d6805d0cfa1a9c46d88e11e5e230486d81a3069e38040288f931ede15242c9850903ca1f748318d2303e607d418d4057808e34f40008e6b0d3e017c33d81a3034e3804731805100ae4162034c02d00b3418c6c54057827e09848d6807b06da484c8bf929900520aac17c4047800239ac0218057090611dc7368e670cf60164037834f008e01a4715816506e2397c73a806b08c6225c46088a90b261e4c28487511a0a39ca034c04700ae11dc73384831cda19ec0218e69000239ac07c8199112e226470088c111c621342c98e730a12193c7a086a10cd61cec7374047893e011c02b849f08ee399c2418e6d1cd238ac034880100ae120c07bd1411cd9011e037834f00b2015c23b8e67090639b433d8047008639a400081651cbe01ac23188951136227c42b902304c244ac08f84ee80df015c23b8e67090639b433d8047008639a40008e6b00de38040cc8e2b02e2225444b8899113e230447185930a12144c739948b093e1cfc35484f504c2047c895406f80b20e8c02c805708ee399c2418e6d0cf639a40008e6b067a39cc327806f1c5603e444c88e3225d01be02c833d1ce6015c23b8e67090639b433d804700860004735806f02ca3dbc09f8e5f00d6118c44b88991182238c2c990cf0a1209847f681f30139016602b84771cce120c736867b008e010c0008e6b1cc6067c0d28e2b1c0205c4037813f112e23042c985091fda404402c8f6f015707cc0fa885c80b3398c02c80011cd60694700819f1c5604fc02b84831cda010c23b8e670cf605c444b88c10b2614247f681d1039e01bc02384b32022418c44c88e3115200a421d8e69069e0c1c1a2866f109a127c878813b0d8205b473a87930c521d3c353805b027901660008e6b034a38040cf8e2b027e015c2418e6d008611dc733867b02e2225c46085930a123fb40e7804700de00a44d78cab00d6019472f8ddb03ca02ac7a78f6e80af399402180011cd603dc02b8d8b00b2399c0ae8171112e23042c985090a2238040e6933120c6160c89341718086116a0aec0011cca015c6c58059090e399c3438e5f050641ac25e92d900c1016602c846500c101660ae847d1cda071402c415d80e6429202cc651000239ac13090eb1f8a380446e898111f607347ab8e2b093e10fc0cf85090a1e398c0ff816680af399407b80431cd200047358039095601646ed806d00ae1444700854704c2057423e8e6d1fc63d5c46e91250d51057673280f700b2376c03680011cd6010c01c8e690956015c2888e010a8e098473384870b060a0c7318e5f00d61a1c231889b10ae408c11e88c5069e0b6c46c8e2a80af015c2c940599cd212ac059804301de440c02c815d00c103de0218e69023e03dc09981351bb6362c255805902bb1194733405980ca12ec22e40438a9203dc0214057917e1102021c0590002010c73180571c56059472f854900c205740b88e670d0206e202cc0571c56010c731854900c211dc7338059211105c67348e6502e2362c0ae8e6708fa45720aec0431cc6000422c858302b905c602b8e2b0086) (ReplayFast.packedGroup 6 0x5046b1888d0d1e03120a0d0b100fe358a044c07d030a0224006807f00f62834468859514d5022604489ed02960fe4152828102be16e2044c14b030a0fe40dd80110032140c0a08159027e022403e86050d321a6c2c34089854a223420b89a701121eac1b786e919cd052e03e818507f20a940dd8243042a3cd412093590f6e1d6c1ed82f305e2052c15a84dc829701f40c28245048607d410a814b04823cd49ac82471ede14046e5424780fa0fe415294b313da14a49f4857b05e60bc426e424180fa052c0c2824504862b4c0fa8241048e01f41fc94b313da140c81b424780fa18147b7828a848301f40a58215236a06141228ad307f2165416d870327d627b40b494b2829701f40fc82151e6a061412183f903ea0a4c0a58a7904fa09e413d818d05322e0c1208188829701f40c28215052607d412181f9031a09141fc89ed05ae052c1d180d08297090c0c6824704f644242a185050622423c0a542d780fa46d416b82db848e150c884827d1f5e0d6216bc50506221d7c0a585330e050a4e03e8f3504861e9a068d08f01a1085603e8185048a090c56981f907f20a940fa81bb17060e8c10a82d70b8617141ed82f10d9e140c14942d780fa07d47b081850486091c1fc85eb05ae4f3c3e483e685af01f40fc83a317060b5c0c68605058e40d216bc2d700f9085603e8f61030a090c1d18b83048e09141fc82a503ea0f1c1e9831306e60b6c67c8d9304290b6e03e81f907f207d4a5989ed06221e9416bc2930c0a16642c042ab90ca2012145c8d10b0106a603e859905320e8c5c1828a830b061415582c7035201f2163c59900f90aae03e81f907462e0c0fa829385320a2e0c684611c7508ce14c818d0f4e0e5a0c4c351144639620c2c189030a1724450418580fa06242e4841703760a9448b83f905160614a5989ed00ea318a0c2c07d03f206242e481bb054a105c1fc89a703ea06147a883d104660a948478292830b01f41fc85eb03760612145c07d0312105c1fc82a50bd606ec145817f02be0612149c90105ad0a2e03e8189236a07e41d4838506be0a9420b83f90bd60a2c9b78706851701f41fc85eb037646dc21681850d2e0cb20c4c4170516184a0c1c18903050a2e38d8f46807f19f4133803f09810a0e7be807c85030a948d48f4283d3255c03ec07d03d1098e0008fef04c609bc6a0427580e2240a134ce071f8e09a42458e8b001a489a134c8e52301097e11d939f1d3107ce35a8a9681ab4924938874c80fb163c06a89e50fb60f943f3826900fa10dc9e1830f10f63ef479387c703e6045203ec0d500fa097a134c0d504bf27944e442559f8e528426e42038e9625dc24540d5823e080c17080d506621eec228412981e604a49184241852e047c0f785451a020b3487c900c82d711540b542399b9a0494709421595a6091401440a5815a029443542059c821cfc72241fd8cd63d02043c6f5010e11b20c9c7e914b50556210821e822b10345a34105a36a094a07ac5992175035607a8115040a163c08a80d502aa114c1d6875d13920c6c3f382e1020a0f5c3ec4155822a0c6c0aa93a305c1055608a819281ab07a406a81550f7627220aac1550636009c3ed4155823e0552051c58d0bba054427c85ff036a10542df94af1a12341c41e8789106222c40e385190146196c01c84430ffe1daa0eec4150095055642e83810b1e08143d7820302aa03540a9839907be0c6c4e481050bee0ff41c687c9239e1d8436681fd116a077420484290eba1f644aa887c83bb0c6c36386f70bb202f48fb84e30532504c229419380d208120aac0d50662055412087eb060a1f943d6876502a607720aac20301aa1ee437d87cb09be104a06ad23d251e064c06a83ef02aa31cc20d841f25c21ae4190407980f2122a06ac15518e603d43f6859d064606343f38e5507460e9c10a871501aa1c3c79f421598e619c20c9c0f5066105560aa92dd06610556639819318f2163c0aa885d086e216c229875d0f8e0a6c1ab81f38e2e03bc953419398e61eec406870325d21f9c96e83a31df61524396871708ca13cc7828eef114a19fc215416b89160a4c4a09130822f1414067406983e6097c639806903ea097c08289c88217366c75481231bc902ae3da86170b9901a6055810b00d207d43ec4069875207d40f9831b022e022c034877502d627241c085f707fa0e343ae91d5042a02f41b58d3f13ea36320b5d2b70325045e0fa84b080d307d40f980690e321c9c392816b10f621b408b8299081e21e454e871080d307d408b81f503e6097c14c831b07421dd411c8069066205e43e58c73048108e69738ce102364bd447b916e80d30c6c04583a10eea4b5c03482391c6a350a034c3310f761dd43f1806910f621b463987e504aa1e5c1ad86ca84bf07d40f4410b83ea045a023c10b008d09563e582418fca1f0211ecbf117b21fbc5f74237980a081e62087ef187907fe571817517a9076e04d825483af263c62641d185361c2411b41c592b60ea20dcc0d71f7a2fba0d3c407141506963f78c50833f05dc30083ed066619143c3882f22f23c9c4fe419d87be10d20c4c35d131a247a0c1c5d715d506067b08b8882e74ce441988b30baa05c63b0823482db211c2e640c98c7218b41ec80c882bb30bc0adc93d0302060a09ec393169d04ee0ad8bfa822305cc54d40f9920e))))) (q (q (q (ReplayFast.packedGroup 6 0x52e17d8217029633b210bc42d0347265c141813a81bf026c14c81fb04c2020c216872d0d52237c48680df073210944258ad5191e265c0bb883f029a4d8206fc3d1180a2ebc3e9856b1079021e072809b058e0a6403b89b91efe07ec23d8481090a094404381a31b41021e78480df0e06021c78740dfa39e3fcc1fe86d9132e481c80380df1cb6155478841a38132026c130872d03463c1c32880390d5223747ab8f85088602f425782171e1639a4a1382810e06021c78641a39d7219ec130872d0ca200e435288dd11b63d5c7c28f2f0886408c05e82171cd209ec74a40e5858e0d540728b6504020944a0c829908f6120424281fb132e068c85f930283471c0c216872d0842107c0d18efb1b6a048c28540e588f61214128872d023e01649cf80710266059c0728565044910fe04c8c9c887b1dcc11f87a2885b31cc21644379536067c5734433896a115a217c085026d10b69488d5b074e131c21682c70856063471d442d848a08cc2da8c730e2e4a44985818d272a131c1d38e3b0857118449f8af88843393c6c18e531ca2324c6eb413d827a2d6220fc0871be1049e0938dd0882729f454d89591501103e1cc8a8a881b043c16b440388064dca205d48918a90fee71f8e450fea37521f7c593117e1112010cdbb1b8a36646c28dc70cbe099c01041279a42049c6b243e98fca2c1a1efc2191f161a921eecb990246049c69243d99a46142a107c58d041d005600a837286bf13f43a9835e804319e43518fe100410f5e3da90dd24b10b3e27c8151038e177434e40e186ee0a0c0708131059d0f0e1e18be702ea2bda16dc2db02110f5609f804f00510e866ef818d03ea1f7218bc49b00cd0b7e16f873f0e7a3b6a16fc1011d9d0b6e0bb8182857f094416d42218e9a1d2c7b3884f0d2a172c25a8700832b093c26c418f873a29220adc15b16c505760bb83be829f4b8401641018e723b3202cc059013612140a783a906aa04020a7c05909021214048809b214a13141d483550e9a057202cc059058e16240c7808900e20654292814f15fd06560ca873d1a950656128807102ce022439e8e130342065418b87e91d5239041d1909f21fe08845e842658e060d540348d351ac2068e0bb846c831f0944132872d00b2047c0c78d291c260afc707847f0e99063e3968059023e4f4c3a6847f031e068c15f83a906aa3aa20d1c1a107523a920c7c11f1a96351c2548657007a453a02cc25100b2063c6a883a105be38643a6811f08f2068a1d0c7031dc21e540388b5f02ce0dfc3f787311c310b7e128826580e2059a0c7c1f7058e0944044807107423d641ee818f0716386418b840b086a29a40a88af2831f0b7c0c78251074202240098059058e047c1ea884909420a5c23c82651c310b7e00981f700b209441d4835500e20e841178e250c660b7a02cc2510902024404d90a500e213141d4835502ce0162132cd51034709940f1898303450996763805f005e06840ca81a3058e11fc1eb808d0112391c0c688491d5e098466e909907523eb41b490ff06e63afc7678e9b0276099425580011b4e272c74543d7834606540d08eaf1c8e02244048fd100be427c2678ee28347068c76a43d1983e16fc57343cb81122b9a1dfcc0f076726ac62842cf94060b3a1d7c7dd05e6401a1d6c91315cd0e961fb89ce874307dc2194397a88a01ea1cac13306b10e3e13c826b0af90e3652d87ef14bd0e0614a8009052d02966d48ed3024e355203ec0a500f90416082807c833f067c03e437790c201f21b9cf5d00f903d607a807c828b051403e436f86ee01f219fc33f00f90d061a0807c80af015c03e436b872a01f2037c06f00f90a26144807c813f027c03e4031806201f2154c2a900f90d7e54c807c86bb46dc03e435b950a01f21accf8300f909ae135807c86a727dc03e434d9fca01f2198c3b300f90cb64da807c8653183c03e40e181c201f2191c6c500f90c864df807c863717e403e4313931601f2188c9dd00f90c3e4f1807c861b220c03e4305933a01f217fc8ff00f90be6325807c85eb14fc03e42f3933201f2178ca0f00f90bb67a9807c85c32c4c03e42dba97601f216bd4b300f90b3e834807c856b327c03e42aba29201f2149d04700f90a2e8dc807c850346d403e420b841601f213ed00300f909e6302807c84a3166c03e424f8c0e01f2123c5e500f90916304807c8483182c03e41f583ea01f2119c62500f90856311807c83f317ac03e41f78bd201f20f1c5e700f906a61ec801319f5061603e865d0d822a120bfd3a10fad057e26383a70bb50566310807c828304d424740d380fa034c2f380cf0796405a068c50512e5032e630878f17e1031603e85e70de226b2044c1f700f901c60fc807c80b338940ad84f6808f173429181e2808b01f42f581bb03ea0a940fc83f9030a052c0448047272601c4a59924102fe032c4f68045082e269c128830d0b921eac45e83e70bfa10ba022c07d111a0e840c6862d00b201142cd845680f742ec03e407180fa052c0fc81f507f20a9484782cf009e0a02023c07d03f201c4506814b030a093c02383a100f601fc04483f903ea06ec2cd829904660aac1cb407180fa061403881f900f6052c12783a107f207d4a5981a901a1022603e814b030a07e41fc81f50bd60224a59817f09c20314127807b0742166406840c580fa) (ReplayFast.packedGroup 6 0x19f40ed8eb91d96368401c909b057e3b4c0b384c106723a5a0edce411d960664709400b872a11dc099813500e2022404b83af02ca37a474a820900c63ae47658da11c26194482580390142144444383ef0016152409c810283a315ec84e41978e7e1fd20c0c58d07d6157208bc61f1535036689881fd05a5029e34386831d4501fe244848d0cca014c13e828721a638bc703833b0a82267c5fc4079850a2fba036c06512f5016e036807880a32bd40ef402781e60602002c2f10009005e5738177002d00161c58051014e00141ee874b004e076c04d819703a210bc34a801501b1009e1c583dd0e96009c14084c706aa0c1c038801507ee1a4434a82bb06f20e12002c0a700a210b41c583bf000a00b41ce8c05183a10b460f808900e22b9c0ee8a9a800b4f4c0ed809b0d72065c366866d000a1d2c015805b03a210bc24582cd00fe403c08b833083a3026c35c8381032e076c9e9866d0e96016c366802b000a0ca422684bf1e3a332417781591a0247241dd40a780a2029c1f3823700e204540ba8089027a0eb20bacc0f131e314209ec90f02ee180460e892907e210042188332822b0dfc54d40a780a21eec009817503a20fdc11a876100e20224053830f027a045460281ef181d045656e839317d22a4c0cf8be2814f0e2c08f820d01f604540538427044e23d462f80a31879089e3f4896107d2310a0e8c0510f7614940e88c05181e07bc60f8227041a028c4db41ef80262d640388089086d0746292801313620e643f48bbd169a2f440388089081e067c56a41758026131c1aa853506e60fdc11a830f0eee107c02686fd064a1b042284051867e0142053cc1f153630145ac80a707da4ce407782e8822b04f4063839302ea307c54d8c0509ca4eb2063c42517dd029e60f8a9b180a30645ac8645105e3c9c9d6816f1d0207445c4405180a204541f34051858e022408a835303de0144053839d005a026c45d40a786a601c460f8a9b180a30742fd8f3080a309e415583530572022408a80710716213c89884571e82076c0288355005a205c06383f3014d0e06247838109190ae60448b83098e0e4415c8014872304540388409183e2a6c5ec8c0515ce0e4460e440996c20e4c7fa4115885a3ef419f823d022a089c142411580e23ef411e8237075a0e4c54d8c1d1e6220bc793811501de0d021f4c5cf0ba90f7635c86ad002a0d52086c10d17110e5e41685ae86872b9c582842d07d10c162688162854f0a9c6178a5b01762ae2153c2a704a607b44b4838d14910a9e1298c290fd20c1410582a712c10c164c480bb06fd08361068afe84df07ec639850a832b10b458383e9032a2c120f7c42d15ce2c1c3f28b0500e229a40cac089032a2bcc12886d0832b02249a588331166052c56a82350ec2175419f8af882974d2c418887d081213fa053c39d002f513c60f847115cd00260538263001209bc34782610e8232bc38d871725ae3f1c12d897506b2450c00b8019001a09440ca80710062052c1aa81ef0a15052e137830707ea0c141a18457210a052c691818e832b003400b93b503f62d240758059060e1df2053c263001209bc13082550e9239840ca847900f60ad40fc80a6832b09541cb84dd032a49b40538661049a00c49bf43bb8ba612d21b7c26107524ee41314313987a23e465c8c18860b0c1c9d288d728cd0bb696482ed0dd60162139c3f1183509c6443901a84bf37246c385551b7908ee13083a904bd07fe4f081fe84073c9c1e84107820e3af20a0cb9907ba35b40928d1e820f099c74840d384061d32067ca551d4902de3358976809b12540f180b7037a07040dd81bf07761b348778377009a00a4234810703f502de05b829304c2033c069837708fe112c1d383a90e9a190c1b983e681a70a4c05b80cf092a0984069836f058a2a1c377894f07cd034e004829304c202dc182915501a612048d640d385fe078c7bd89f50915033e18282ff04c2002406791551d3208ec2408452819f00240f1826121de0ddc4fa847f1d3102de149847305260984234800903c63dec22990a508f246b204ec4730505002612781e3001208ca020c1bf000e033c05b400984c2120c23982610906078c127807f00121a6c7bd83770d9a0eec24a80410b0a0cc47e3916119c20c4c04e8505019a034c0fd409d8e4226f435e404186ee1bc43738261090600247e3807f20ee43341f3400984c20024241824f03c611e4119400984c20024241807f03c609bc23b8f7b008202740f1848308ee3dec23d81408013120c004845284df09cc000826f04e2353a139c2730001120e17f8caf060909ce1398d4488bb0b1c0a2445b847234a222ac13b085a30bc4c48bfa833b0e640ce445386ee4924141445188a21cdc39f8edc88a33b343998ed0888319a43a990b90c861ea2212cbf30fd22f6220fc99b164d04b627480bb025a4c9a165cb7701722af2144c071053101260a1947b1fda0124141402184a600846c84243960a0fa45734225895216420a5c2d30295085e00990b705120dcc02c41a397b630ba0adc20d15c9052e9ae815a820f041c1a6412384a2497a06cca1b00b2123c7f480d92261037e163805910920b2ca13408781ca0b1c24282510b12037c6d282c704a2121424080e5013607ec043858901be10b403b812317063af49e98ded0956052c1218ced0345)) (q (ReplayFast.packedGroup 6 0x1cb4103407f85e2078c07a8c3480730a4c1638251014e30d414982510112029c5798039058e01641b9809700fe028403187ef014e0a4c026805906e609445b48497165d029e01c8293058e094402c8373012e01fc05083e301124ce44178f27034a52241d640a187c6022457f8c3d267220bc793948903ad01fe01c8c19052601fc149805906e6025c12882c70072022474683e7075a05d4602819f16b1025e0388a9b00720a4c038805906e60dfa048cc1305b621c201cc3770e9a11d412780392055023620b89ee80ff11fc16f407980f20f0c189406d8f6e1414198406583c6034416a405f8dfe1ecc1ba85cc80a7163439682b1011201c4029805f1c2a05440318a650da63b5436886fe80c70f84002843480bf014c03880890b1a14242a493b51df2390c0bb80050a1201c41588a0501121cb475580650ad21bfc170820c80a701c4044858d0a120f842a48053031a21243ee8e1502a2054c0008d4d19fa068421a8a63073e0134561405380a6000407e405380e214242c68cd519ae0124198403983c604c4877402f891212343328089007221240174039871e12342448665011200e41ac805300be07dc123827d226240ec1b8837d0f3e098c146802c80bf00e41ac80530aea09e403a848d0912199462485cb011210e42e680ad16ae017c5fc903b0f320c5a02fc66518920d7c796806680a701d424684890cca31242e580891092062c77c827d17f2051c1af854100ce4464122849b00a500e617f848d0912199462485cb03d2092c03a803880a721240c5827d01e100be13e807a804b00940008d4a804b025c04880831d8200bc246848904d619940448053069e39040b2836906e20d8c702884904fa08cc012949d0046017a012c5c1091a0a1c012807e80bf047c02f8ea1063a3a8a029c083005e02447208089031a40ec179806f17f100be044802f012e0244760805300c6023472083a7069e0ea423f8083213e0da487f80a1014e017c0118cd10135017e02f811f00d9029ea4e803319fe026a050c3a9196e026c011841f005a2ce435680148137272c938408d80be047c1308287293a02344048fd11c82427c053845e80c7024404b8063005d014e02980639f5a3902029c2c700c6020c09b8053085a1ae435686b307520054183802d19a2008c19d8e41213e212403a8369083a07547454053858e018c12885890716014c1894063831a3902029ce4101060854163909f109243fc1f380131e46018c20f8053050e5272031c2610462008a029c34f00be047c04688091e5e408c74a402f812e0e2c0488083091600bc044808304a20b1c2c481590626081408082df10920634015866b24be061409b83e71cf21ecc031402f8106122c16380911d82047c396874d109e0224017884900a606cc72d402f81060944245925f026e03bc04486cd005610b439682c70b12025c1c580911d82017c08f945508ae0efc067804d03be00b441f8829035a00bc046838711c6026c3548e5a81370b1c0c6836306da0da41cf80df1245025e0028ea8812302440cd8ea8812305bc0418cd91e260b1c128808900e20cd40b3833d06ba00dc21683ad02ee05d2036d16b2045019619c816680c7051c2194041867608d201fc001026d00e60208330806f0574067403587c609ca000c135013600d4216800105da002e026802c800302240058485006a1d2c396800108aa00fc3898014806b002c24080010266022401a847b04a20b1c2c480050106047c01b873f1d7236846f48ec10ca200e4050867b00ca110c443888b1fa2205423180c301820fb46508af3086a301201fc2510136162404183a901ca2f2c61e81530421000600584810136001446680010751001e32983de80030c54005848500c63d9c3a5842d0e5a001424088cd007e0244003803508f60b1c04b809b02660e9c18381070f66004c11a83f7056e09748ec833d0cea000403686531fa60f7a083c3a7005a0efc0678177020e0db41b4802500d9041e08f83fb1c81033e044824280db047c0008de31d2e099c0cb8e9280c700140058481119a00fc24f8091000e00d4242809b023e0f140d48063075204cc10a815900da1bfc1f38d5d22ca253c16280011d2e041c39f8a5480db026c1d480130749018e01a800b08f6047c6cf8da1032e04cc6b3403f806a002c240848505be511c01f8d9d0952369a01fc11f14aa12b475f4037862630f447c82b30a7900d600584851d9a002c242813508f6120408f8da51d7a3b1401a8039006e04cc6f6403780da13bc31390a8801704d41ca800b08fa11dc03d829303ee115401acecd1b4a12ac75e400b872a11f423b809111da04cc09a8089012e026c08f800b0e7e033c0ed8037007e29547488de71d76383c1048063014200d40cc8e3d0b4e13cc08188a702721fe201fcd9d0632368c6b881d109e236aa01bc09b0122025c09a813311da0e5406781db00e211dc0f7800b08fa0a4c00086530e7e01c408f807b05e213cc0fb8167114e115418a833d1f0a00dc6ce8da31b2e00fc6d44037895600dc083821883b709ac16c81fc819f002c39f839508ee04d4002811f019e366a005c0051d520e5404888ed026604d404b809b04d6002c0ed81fd849e3f1c11982f1056a4e742db82c104b9076e0ed8e9483df44d419c82bf02cd076e005839508fa11dc09a80710136) (q (ReplayFast.packedGroup 6 0xbc16380dd085a000426e824f205201d48c98255006200bc012802d0e920dbc045908f24920c2c860875300bf34cc6a485551aad0166045850a80a7009423f802f085a012c22a802d011634646a584ab1a8d012e000850a807f0004389862d004a4c8c35693ab08ce464c22b8251091900c6018871313fd00c6018804d158600bc018804d007e012c5858b0d167e03cc14d87e506ae2d049488b1e80970134593403f800228aa018c00103f600041278dd304a200bc0128031074e0ea494883f5009600fc3a5874d201e414c33581c5010a423c1ec403f8002093c6e98031074e4a44017802508fe0164016850b08aa022c50c40318002093c6e9802f004a00c41fa803f029e0164029874880b3093c11f866100ce11e487640538e2e00b2025c0d505ae023c4f4866d0e9900fe00480d504d20b5c0478e9880630004128870306aa3acc6a285a101161bd2017c001004a093c0fb828105520c84128802f007e0054117801703f60d5400480311232351475480850a3e28aa01fc001049e0c841548713000200fa017c001049e0c84154802f007f07ec3a58039802e00c2017c70d0e260adc1d440258002093c981803708f640ac26e8713004a0a0400a819107520392012c001085a4c0c127803708f640ac01780250532020c26e834d093a1c4c13a803927be064402583f90b120d0c00082990aae180401f8001053218040f0883f105206ac0d7814d06aa131c8df90b9070900fe1c585aa80730004981802f004a0a6401b847b09ba09d42c4842d002600e40a6803f07160c241a1403f800200dc981802f08f6137413a8481002600e42168025029a0a642c48083007e012e0bb8342807f000414c872d035610840168825073a080a01cc2f500720e9c072403985ae0bd41d485c6806f000485e402f80022d941a08200804b0b1c96c401780023d32009c00103f5001604c8093005100061788039002e01c4002803700022aec009833f28c210d45584001802e00dc01c8001085a00fc0128c41014600bc1d940258072001400b8407004a004c19f804b105e3c9ca448c271f6a2db2025c017004a4d2c5b3906f184900fe00b83e3006e0014000842d00723184621833f0b3e314a01bc039002e101c000842d00e21eec30c837b009600bc1df4017805e00dc60e8c0f00260004216802500e2022400b4037800a26dc000842d0f760fc41df803710e20bc46024001800201c454d800100e2014c4b08053000201c402c803f06fd01660008071058e0b841bf405391f20006029802f181e093c17c800500a600e4044817700be00044388415124e3d84604400180be009401c817700b200bc12782f90002014c0388089230a20f4418933917ea178483794af0392072c5a88bab029a02cc00983cf14963074115821d170224ac3218b211ed606340bd894a80bf014c1f883ed183a004c5ac4059805e093c17c800500a600e40448c0302a214f4606860110e216341d58d0e805f00041638465005e0512029c00500a61fbc02c82c70a9200e4203805f05c2282c196405f80de016602c80530fd200e41f38c530026018c5bb405980a600e40388245007e0be40568206807f0914012808903ee004c1708251019200fc0c6805906e60adc360817e80b30004012807102ce0e8c5c182fd0bb6085c0ec403f80020b841288311002607dc122802500e2197420d8217043e01640c2866b0916135c01f84cd00be007c00880ea80a700e42038025185e178403c8053179652bc6254079807206e4037c0f503ee0f9a029c00500a60f8c01c806f189e05dc4388c3f110a0f9a037c089048a0be405082e107ee1624187807880a71f3c01c802507ce07dc00980f501f61b5c0d1403980a6022457f83cb007202240ca4053804a02240298adf0e5a00e40ad83ad00262b141dc8f611595014e3968039004a0224002891315de004c56486d3076100e6038808914d10096029808915ce01bc03f8053004a307401c82f101221f3c3f0810903ba300a048c03900de01fc0298025183a0fc40448005012a0244037802500fe014c038813d181d02560298c048073014c2168c1f085a01bc03f8053004a30741f885e300721b340388089082a303c49483d1180a20f443480a6804b01bc36880950f7601fc0298089004a30146078ae70146307a012c0390dbe1bc40298089012e0d6c0c681ff000a081423c80250e6e38ec72483a30d120ada03fc0711536014e029807100721bac216807f0c3d029e22482be80a701fc02988f880ff014c03f80390dd60254037808915fe30f49a5882f1e4e5224625409780721bac04a86f1011209141708589058e061403c407f80fe078c07a800507c6033c1df8037291221c441e883107d6094479d82f880ff078c07a8053048a10b415582510141014e0f1807101121cb403f8053012e029c1d680f5015b04f40ba40a780a61cb4038837e812f014c038809700a601fc39681e301124d2c4178f270fde1fa40c180f50815025e3f7895280a7078c03f8053000a03d4038808915f2069c558405380721bc4009807f0e5a01c4044858d000a025c029806302b20834534818508c232e204bc58d00e2022453e84c9159101fe044807f012e004c04a8af300c62d9a04ac03904a2112404a89bd00024ae204bc097014e04d449240a788920944070848e812f) (ReplayFast.packedGroup 6 0xe8c7088315002a1dc402086750d26034c0308fd3000e01a412f406d800200ec029842d0102108c0fa80e900b2002414a8f63012600fa029c24f00ea020402c874b0042085404a82f900da3cdc000824f0f661b340158059001207ec7f983fd00fa0bec14782950ee20cbc002850700a501f61fe8ff30f660e8c1958e1107b63a1c4cb406d849e00ec17c80590e96020403a86e5005a1ecc366802b1ece008410a8095001249542688085012e02641ed8f9907ee11aa01dc00902c201643a5807500fa25dc036807d049e00240b080590e961a4c2e584d7004211cc23d80750dd61b3401582f908d20cc4141803b019a0004216850b022e02ac0a8845a80fb002401180590102028c24580b5000a01f417f40b58002007c02c80091e2a02d40718282816b00040fa941f05fd028e12780750dd6008c366802b00b23d9c010809505f20024240925f016a007c00c82af016e0a4414a8fe9064e009405140b7849e01d4375800902c2008c366802b00b23d9c3a582210a0a223a05ac24f000201d402c80091e2a1bac04a829900461d2c382902b0c6a018a056c001055102ae2168030814f0164216874306e61c1408b81f500c5028e000842d03f610643d381eb0a16045c0a080a180020a6421680cb115e0dec1db90c4812f093c1e989c4806700cc1364073829a01be184824280c70004216850b021a090c364806316ed00861278001085a025405087a7012e08cc0fc832101ba0aac17c805900121cb403a874b00de135c05b8977091e19b40f9807301023d2c0748181004102861278001046607e402c80750e9601bc26b809ba24207ea037c059090e31ec0374097849e000404b823303f20c8415582f900b201d43a5823f1ba64484a0e84d70a76036424640978002093c19082ab00b20be4318874b0466025403a871b005a1154a0e86cd085a1e9c0fc80dd04d6374c1378117030207c405d83c70ebe1d8407c80cb1db10256232845c80af015c17f40918b1a0b3a032c1bf00c9023e0048d5c8113002429a408180b242fa03fc1bd015501e60f182d480eb4f4c004407183ee25a2036c1bf00d901be1238f8c80d300041294067811604b2031cb590fca2dd202fc6af1df1016635c800880a707040b6404d8fd21c7a021c0010dfe1b34074858904a6010c6178ab916e617841f6906f106a20cc42f88b323a22e7c7b08c5f0f620b1c1288c4b187a0b3c27c85ff0876083c02440438d9a1bfc1638251008613a4000825301d23682024c58902a2146c3b0823502ce27e2021c00104a62d8c5528c27184a0fb41f485dd0ec2126411a83b5176e23f45fd403f8c8e00a431a83c923b500ee0e680488063014c620402d80123d042af9131001a34da005c1f90376207c0b14009800200244e0800b009a0aa4016400b80121c6c018800b0bda3d92005c001001200c49738113023200fc0fd8009054a0a0400582510e3607e41268045074e25ac4889333068e1d2499e803a807f42fc004403180121c6c3a5800b00121c6c018847909b900c6000800b0012046c018811902262704021803f0a15010e00080170012046c0fd800b0062046408982510e360e9c1d48417060e24441fa802501360d2c8298748807f00040fd803f06aa131c183891107ea00949798ca6807f121400489c1005a022c6a24031800200e40fd402583f2111a005c001049e374c004871b02360ad2004c00918e60004005800900d2090417c8a491456287c5298909004a282a005c42d00020024120800b064209441408069067e0a640188a73161a2c9c5858b41165a1014a30829b0f62177450583e90e520e2c1aa876106060b22018c08b0002002c19f82990502002403480310e9a1d2c375810501d234646d2803f12ea005411d403f8c5a1a546cb918104ce010a018c00904820c84356848507ba00541d48d44801700c40058c73001100c60048c73000200240348241005a022c01892ef05f226cc01f8d2880630004004806908aa00c4016808b0482346417c8b65247235c401fc03f01ee0544029c37b180900fe55d8151188100ee81f8702806302ec30f8c28805f00045248a1f1972294a012c001031d002601880090047078c37791470e9a11fc149400980a61c5c017802d0002018c00b803700a61c5c01f8031005e0094011918f251a3f1ca50805900120b1c06e804b1a4623c401d405980023f1ca508f8704ae438c06e850b0077022c02f40238002014c38b80631dae00dc01780250076008c23f850b011611e405a403b800200c4029871700c63b5c67381fb07f2005c01b82510b1200fc01780250652199c4a88479058e037401d806f211e4eec161926b00e20e2c19d836506d2019c04080ef00b2014457985151aa901c6685948f044a1152037c0010cce0fe416b8561063e268c98f88cb07b1018e000803103f60fe40298717005e0094031802d0e9a3a6411d91ad24920ce416b4063800200c40fd83f9006e09442c480530e2e00fc017802504b24a347e3825b0916003421d832929160b1c06e802d00de0e2c0e2814d06122bcc0318aef09f21764045890480df0004285808b22360992033cca90ac24cfc1158dc113d9014e000824f00a6374a01dc001074e131c3d3818d0076022c0c440538e960004017842d00a6142a031c001144d014e000803108f2014c01f86b312a2)))) (q (q (ReplayFast.packedGroup 6 0x346bd400f849e10b417c8030800f000400181fb03ca0d02002c24f000202b4001833f11960a04074832105f2001403480070fba00346d0824f00020a0407483210012098439680110d52003c46d88df1fa2227c00a801d14ba00642798473024a346a00ecd690342345200ccd1d034236ba00ac48108f635ac52e8db6802301646d2400f807a0024130872d0d52194446e8f57088a05440a98a8b002a1c4c991400d80b20024130872d1aca35f46bc86a911b6238c7e8838714ba35dc23d84731a2e00cc6ba40078002000c19f8005119602b414080e9049e00040048099001a003c00182f900b2348c14b83d50446287403b8d72800b01d412780010716000c19f80ad06421624465828101d205bc17c8009000a0264691802e800b093c00081fb000a000c19f88cb015a0a0407482f900b25154357802923b61ecc0fb83c1015e113c1ae40058006079c00b82810f66007c008801902fa0e8c1b983f70db20abc65f4003849e000400280030032004400f803b00ea1b3401580591ece1d2c0108215012a0be40408713000e0074012802d03f6093c21682d12242207c182402d80b200244b7944d23050096127801d012a0be403a8003000a01643a58713000e10b4004839f00810076127800105f201d4001800500b21d2c389800701020064008801f0d9a00ac7b38095085a00240b38703003a467432485430cda0abc01285c5029200b48c182d103f500b600081fb07fe46641d14025849e01d402c874b00060be400281670e26001c381801d0c9202040049115074625ba00ec52927d5001e00a834902ce14148864005849e000401d82f9000600442af8019003e01d4366802b00b23d9c3a58021042a162404a842d03ea0a2400287b305023fcc1fe947d0ec20b5c012814d008e13442668081091615c40418401000e0e2c18481b115e6209c41484f9116221fc28d85d916c6339456f4007800207d400d806d119a293a002c00103ea000c00c801f004210b40028081000e0474012804b003707d469180870215001600280078002002401d800328fa07cc0fa908f00b21d2c0408649005a141488a4005849e000401d82f9000600442af8059085a001404283d8800b093c00080030032007c01283a30716025414481f5007601d4010858905f210b4004808304fe001c21e8005011a507a003c1f5085a002411683f905ae053418481b115e611b457788270bb24bfa002c095051207d401d8075004216242168009087a28c408780508007093c01d80591ece1d2c03a8021012a0be42168009000e000c00e805d00c2001400d843d00a6026401f40538002006c002805d085a0f6200dc24f00b21d2c17c80751ece00ec0408003003a0024003809500420174030839f0e260014366802b042a265c7f983fd0692014c1b3801a800b008403a812300b21d2c0048063099a1274002848a80c7093c02c874b00ea002400382f9012a00847b3803b0006007402e8061073e286c0e980811c060a240fa86cd00561c141a6847b05220d843d9806280c30164004871300c201bc00780a9069a11ec14b946b0162509a037c00100b200240028fb101cd018612786cd0056085402c800900c2001414b832928d628a44cb821b1fe50186127842d093a476c04b800b0be501761278001003a07d40018007010200ec03a86cd005601647b3874b0042085404a82f9085a002426892952326025c2af8713010a002c01f8383070a17d41e6827b05ae173467685070eaa0d1201fc009073e09fc0b4840c803b000401d800301d2002400e8093013200fc0fd401d8002001c04d824f000200ec0018007010201d4366802b00b21d2c3828f670042085404a82f9001203bc26b84d1010a0c6c21d884f242a061c380801506921eec4f9874f05320074127800105f2293c5198a1f017e0244529401d80020164004831b052e0e2c07482610e5a0294129825f0c9e104c35480910ed1000e1278001000e00ec03a86cd005601643a58021042a025417c842d00120a0406e800303f6448420c84d1012e017400e85cd0a0e475c3aa838307120e7c13f8085087611542858117014a02ec04883eb16bd017601d807500420164091812f0109000e003807500b2002400189ed059a0172001c24f07f200240f9800700b23d9c3a58075012a0be421682d700de018402981570d22000c10e8aa080df00041fc82d7029a07d404a828101ba0024003808100421624216824900e60e2c0374073849e00041fc82d703ea0a04040802105f210b40398ced00da042c025407380b200248878f45043a12ca036c001010e08a403b406187f201640048385073e014c16b8a1b055a27b2029c059001210fc0b4405180e60b5a003c24f0102025417c842d000e0a0401681f50083010405080fe8083000404a80dd085a1e9c7268179226d00b604a842d0f4e00b42158e4c805b0004216809501ba0d4406588af07ca043412184090601001e0008081007601d402c8f670e9600842c480950012001c06e877328d6403c8c1866b071600b41488083013211ec002849d069a03bc31a8051068500b602c8040800f093c040803b00b21d2c03a82f90dca00b400380419ebe35bc2454007849e000401d82f900b21d2c04080750dca00b421680950f4e0024130872d00a60ef41ae8299084607d40f580e900da) (ReplayFast.packedGroup 6 0x14c7b0804510ee1e9c0c685ad1cb9000601b8053000a07dc03d82f100022a6c602801b09f21774001805917f6071c0488031106610ec45985d500921d8414580248007000454d82f1180a177401b805309f206d400281f700f6004c24f8023150e307c5ac80730f6217fc01e94970d9a02444178835093221d442f829d053e208c13882bc800300140fb807b002600dc02982f10002008c543806700e651843668003003a00bc0a5800a8007518403382f10fd2089c621808716ee1d842ee8499046a0ed447e8bd0800300140fb8013006e014c1788003001e3094552804d0fd20edc5c78c3317be10140aa800111fa2eda001c00503ee01ec00980090022019c038800300d200944bc4009800a07dc03d8013006e014c2c482f100960f8c419882900123d84670816f0946002c3f4822702e22f42005c2f1003a05cc00c400980660f8c002803700a60bc4004801d00560fa4202876111fa08d400c4009800a012c418887d07c6100c41988b300661784009803700a60bc400480310fd2007c00583b9080a23f400a808d083e310c5bb88e917a1005603881551699002e00281f700f616241788b93012613e44038071087600940244005806e0144178800503f207d403d858900c201dc0428f6109f206dc30080270f0e459c87f9259080201d400a8705191e27ac0368791093e1254005883d10820d3443180ef00521fbc0318ba0805301847b0803700a20bc403b84f91712307417382e5054639ec150806b0926225422f402789f234247db8407004d00560028455006e01440fa808502ee063403a806d00623902002c01300c23d8404582f100ee177401b8051004611540218005106620c401a801b005200ac459887d07d20edc36a840500ca00b400a842911d20222011cc89037a0a4c04f807914421d647f3400580c232243c380ed0e461c747b0803700a20bc403b858d011613e40a880090066010c0188005010620bc41a8833011e22dc41088a31052008c0778a2102de3e8c2ad84a5035a16a422c838b009e05ac60e93ef16c100de1638465028a0d040f28036809b01340074093911200aa037caef033a2eda033c96100210156077805480af25cc92c4047818a1ecc198806f137a119c2838057008d00160338004808733ac0024003800a000c021408d8006031a045c003022900060018001054d009e0138004806b000c01a408785960012042c00307590206001820c80ff093c1eb407d8252001203bc003046d01d6001823c80e700041b5406f80060bda036c00301ad01a6237800480cb000c3ca406386460012030c00307cd017e001824f139d017612790ec80b330a40024055998e0012029c0010531014600080dc809f177c002404ba5520012023c001283d0106000824f205100fe1278fc8807b02e4002403b817a0012019c0bb000900c62748004805f000c62f402d80062fba015c003173d00a60018c5c804b0004074402382560012010c0030df9007e0458004803b000c61e401b8006306200cc003179500560018b728023000c55c400f800630ba006c005103a2e22003c1bb000d0026002812d05d60442002c0011492000c00081ed000200345298009110a29040078a27000a0ff4186830f14720b7452240058002003c5138009001a294c4428a41000a293c50f82e31ec21b3451c9015146632b41058a570f862912007c003000200240068a53110a00145278a5b00e24adc5198a1f0da601541d8400d800200240028509001a29840078a2700e207d40aa80e904a6059c1098d70801f00041278009001a29840fb80f514ae3d8451c840510de3424520878704ee1f5a006c0030002064a004c00300020e32003c877008900161498001000a09445294005800e00242848001049e1ed41638495002e07ec7b08079000a475c00f941f0292050c6798f6d09b6490415787d51cfe0272002c00300020b1c002801700f23d840fd8a5b00160bfca0f85070eaa3fcc1c6400ba4b243fc7b0847908d211ec239809d06ee0334032815f0cda34da004c509092a078c003807f013e32241258a20800f000c00081ec800b000452440038102093c0008003000a07e407a82331196001c1278001000a10b400581f50486155c0fc80f50532323c41f88290a1608cc00188cb02de003c00482f50b12006c6778d228013093c0078005001607d40fc80f5000621240c682f900b20034004400f8002093c00281f503f203d414c8003109206340e182f900b2418c09f8ef9039e05a400886af060e029ca4588448017093c0fc80f503ea000c17c8059050231f448c83fd0016003a008c24f000607d40fc80f510920be402c83f90abe003e02f82d6801b002c3b680750e96157c3818a1b0d5e40840c593eb001207cc324400b8002168a003c24f03ea06ec0fc842d092a3db4815877b08ce1c34005810308e64fac19b8376800b0014003800d049e000405980dd000607ec0f2816f05f210b42858117017602ac09d81510046003c5ad839b01060484093400d8002093c002800701ba000c0fd81e502de0be4216800d20c6142c08b8181015605440e38833105208e40d5400f849e000c17c80db05050036127800700060be402c8009001a0e8409f87dd2472059c027839f052d00360008005000e03741278001000607ec0f282f9085a060408b800f02a2)) (q (ReplayFast.packedGroup 3 0x1afc00e400b800a00048e78ff30cd207dc00b80370016119c220807f0eaa015a005c00103ea00140fb807b006e0ff4187818d05e2005c8e78ff3001210ac7b08003123200e433480530b12122c02e80830042002c248800d0ee21d4c5c183a300de394472c8e4f194606bc6528e530aa615442538396801b27544b9932300b60102005c1f7007e52a44ea400983ee1254261803f137a26a40234003806e014c00281f7000207d457381770c02006c7f98761239e1b341fe80170f662fec01880091ec2000c60f8b5900be105401d805480130bc460285d9003600c401b80531712003420880b31a0e053416b400383ea) (q (ReplayFast.packedGroup 1 0x2401c89190006002c040860102ee522441f88291006003427c855908b2122c02e8083004206ac0d7814d0726265c04680b3000e01f4049400d85e2) (ReplayFast.packedGroup 0 0x2f1006e00140fb807b0b121ecc0298017000207d48e78ff30cd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32967 : (runProg 6 (evenMask 217) (s32967,get4 s32967 0) p32967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h12 h24 h60 h64 h76 h80 h88 h96 h100 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u80 Z827 80) u96 96),Z4716,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨Z1553,(R Z5733 u96 96),Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R (R Z7203 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z139,Z3617,Z139,Z139⟩,⟨Z1024,(R (R Z5112 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u100 Z1859 100),Z6075,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2588 49),Z7529,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3874,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1200,Z5308,Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6541,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z7719,Z2785,Z2785⟩⟩,⟨⟨Z554,(R (R Z4358 u60 60) u124 124),Z554,Z554⟩,⟨Z1408,(R Z5535 u96 96),Z1408,Z1408⟩,⟨Z2238,(R (R Z6920 u24 24) u88 88),Z2238,Z2238⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3395,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z922,Z4768,Z922,Z922⟩,⟨(R u93 Z1595 93),Z5797,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2468 80),Z7241,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u1 Z195 1),Z3672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1056 29),Z5158,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1925,(R (R Z6248 u24 24) u88 88),Z1925,Z1925⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z7605 u104 104),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z354,Z4044,Z354,Z354⟩,⟨Z1327,(R Z5366 u96 96),Z1327,Z1327⟩,⟨Z2165,Z6731,Z2165,Z2165⟩,(R u103 Z2829 103)⟩,⟨⟨(R u12 Z579 12),(R Z4471 u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5584 u60 60) u124 124),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u45 Z2298 45),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3045⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z962,(R (R Z4835 u60 60) u124 124),Z962,Z962⟩,⟨(R Z1734 u36 36),(R (R Z5850 u60 60) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2516 113),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z269,Z3729,Z269,Z269⟩,⟨(R Z1121 u24 24),Z5201,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1971 u104 104),(R (R Z6449 u24 24) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4178 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5416 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2185,(R (R Z6806 u24 24) u88 88),Z2185,Z2185⟩,Z2867⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4551 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R Z7013 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3536,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z989,(R (R Z4902 u60 60) u124 124),Z989,Z989⟩,⟨(R Z1789 u36 36),(R (R Z5872 u60 60) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2549 113),Z7491,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z3797,Z293,Z293⟩,⟨(R Z1169 u24 24),(R Z5261 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6478 u24 24) u88 88),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2769,(R (R Z7679 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z504,Z4251,Z504,Z504⟩,⟨Z1388,Z5475,Z1388,Z1388⟩,⟨Z2217,Z6836,Z2217,Z2217⟩,Z2946⟩,⟨⟨(R Z747 u16 16),(R (R Z4683 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5687,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z7088,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4721 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5737 u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),(R (R Z7215 u24 24) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u12 Z155 12),Z3633,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1031,Z5121,Z1031,Z1031⟩,⟨(R (R u100 Z1866 100) u104 104),Z6118,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2602 113),Z7550,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u93 Z1286 93),Z5312,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6564,Z2136,Z2136⟩,⟨Z2796,(R Z7770 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z559 u76 76),(R Z4378 u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1412,(R (R (R Z5539 u60 60) u96 96) u124 124),Z1412,Z1412⟩,⟨Z2242,Z6946,Z2242,Z2242⟩,Z3011⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,Z4793,Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),Z5806,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2492 49),Z7307,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3691,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),Z5173,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6350,Z1936,Z1936⟩,⟨(R (R Z2653 u36 36) u60 60),(R (R (R Z7635 u24 24) u88 88) u104 104),(R (R Z2653 u36 36) u60 60),(R (R Z2653 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4126,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1336,Z5383,Z1336,Z1336⟩,⟨Z2172,(R (R Z6752 u24 24) u88 88),Z2172,Z2172⟩,(R u103 Z2833 103)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4519 u96 96),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R Z5595 u60 60) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124),(R (R (R Z1465 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z6979 u24 24) u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3489,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,(R (R (R Z4856 u60 60) u96 96) u124 124),Z970,Z970⟩,⟨(R u100 Z1749 100),Z5856,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2521 113),(R (R Z7339 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,Z3741,Z277,Z277⟩,⟨Z1138,(R (R Z5219 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1975,(R (R Z6454 u24 24) u88 88),Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1357,Z5436,Z1357,Z1357⟩,⟨Z2189,(R (R Z6820 u24 24) u88 88),Z2189,Z2189⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z694 u16 16),Z4608,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1490 93),Z5646,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z7025,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z997,(R (R Z5070 u60 60) u124 124),Z997,Z997⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5989,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2553 113),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z297,Z3823,Z297,Z297⟩,⟨(R Z1173 u24 24),(R Z5266 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2046,(R (R Z6486 u24 24) u88 88),Z2046,Z2046⟩,⟨Z2773,(R Z7689 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R Z509 u76 76),Z4262,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1392,Z5492,Z1392,Z1392⟩,⟨Z2222,Z6890,Z2222,Z2222⟩,(R Z2967 u60 60)⟩,⟨⟨(R u80 Z757 80),Z4696,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1506 29),(R (R Z5695 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4726 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5741 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z7229 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3642,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1038 u88 88),Z5133,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,(R (R Z6188 u24 24) u88 88),Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4006 u96 96),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),(R Z5341 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z6656,Z2151,Z2151⟩,⟨Z2818,(R Z7806 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4412 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1418,Z5566,Z1418,Z1418⟩,⟨(R u12 Z2255 12),Z6952,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3019⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,Z4809,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5814 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z7313,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨Z1095,(R (R Z5180 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1946,Z6380,Z1946,Z1946⟩,⟨(R u100 Z2664 100),(R (R Z7639 u24 24) u88 88),(R u100 Z2664 100),(R u100 Z2664 100)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4146 u96 96),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1343,(R (R Z5405 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2177,Z6759,Z2177,Z2177⟩,Z2843⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4539 u96 96),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1472 29),(R Z5607 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2313 109),(R Z6984 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,Z4874,Z980,Z980⟩,⟨(R u100 Z1753 100),(R (R Z5860 u60 60) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2525 49),Z7344,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨(R Z1143 u88 88),Z5240,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2019 103),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2749,(R (R (R Z7663 u24 24) u88 88) u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z472 12),(R Z4210 u96 96),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1362,(R Z5457 u96 96),Z1362,Z1362⟩,⟨Z2203,(R (R Z6824 u24 24) u88 88),Z2203,Z2203⟩,(R u49 Z2895 49)⟩,⟨⟨(R u80 Z710 80),Z4616,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1494 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),(R Z7045 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1004,Z5081,Z1004,Z1004⟩,⟨(R u103 Z1809 103),Z6052,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2557 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z303,Z3848,Z303,Z303⟩,⟨Z1191,Z5292,Z1191,Z1191⟩,⟨(R (R Z2053 u36 36) u39 39),Z6508,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2777,Z7703,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z513 12),Z4294,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1396,Z5502,Z1396,Z1396⟩,⟨Z2229,(R (R Z6905 u24 24) u88 88),Z2229,Z2229⟩,Z2979⟩,⟨⟨Z776,Z4703,Z776,Z776⟩,⟨(R u29 Z1510 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z7125,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4732,Z907,Z907⟩,⟨(R u93 Z1591 93),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R (R Z7233 u24 24) u88 88),Z2435,Z2435⟩⟩,⟨⟨(R u100 Z183 100),Z3649,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1042,(R Z5144 u96 96),Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z6207,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R (R Z7572 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4031,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1316,(R (R Z5349 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2158,(R (R Z6719 u24 24) u88 88),Z2158,Z2158⟩,Z2822⟩,⟨⟨(R u12 Z569 12),Z4442,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1425 12),Z5576,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u100 Z2273 100),Z6964,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,(R (R Z4823 u60 60) u124 124),Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5844 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z7330,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z261,Z3718,Z261,Z261⟩,⟨(R Z1116 u24 24),(R (R Z5187 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1960,Z6424,Z1960,Z1960⟩,⟨(R u100 Z2673 100),(R (R (R Z7644 u24 24) u88 88) u104 104),(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨Z406,Z4156,Z406,Z406⟩,⟨Z1347,(R (R Z5412 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2181,Z6772,Z2181,Z2181⟩,(R u64 Z2851 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5623,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),(R Z6993 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z984,(R (R Z4895 u60 60) u124 124),Z984,Z984⟩,⟨Z1765,(R (R Z5866 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2529 49),Z7351,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z289,Z3773,Z289,Z289⟩,⟨(R Z1147 u88 88),Z5253,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6470 u24 24) u88 88),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2762,(R (R Z7671 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z492,(R (R Z4243 u60 60) u124 124),Z492,Z492⟩,⟨Z1380,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1380,Z1380⟩,⟨Z2211,Z6830,Z2211,Z2211⟩,(R u113 Z2933 113)⟩,⟨⟨Z722,(R (R Z4662 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1498 93),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),Z7082,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1017,Z5096,Z1017,Z1017⟩,⟨(R u100 Z1852 100),Z6061,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u49 Z2577 49),Z7516,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3857,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R Z1196 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z6533,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2781,(R Z7708 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z522 12),Z4334,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1404,(R (R Z5518 u60 60) u124 124),Z1404,Z1404⟩,⟨Z2233,(R Z6909 u104 104),Z2233,Z2233⟩,Z2991⟩,⟨⟨(R u80 Z818 80),(R (R Z4710 u60 60) u124 124),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1534 93),(R Z5721 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),Z7177,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3333,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u80 (R Z828 u76 76) 80) u96 96),Z4718,(R (R u80 (R Z828 u76 76) 80) u96 96),(R (R u80 (R Z828 u76 76) 80) u96 96)⟩,⟨(R u29 Z1554 29),(R Z5734 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z7205,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z141,Z3619,Z141,Z141⟩,⟨Z1025,(R Z5116 u96 96),Z1025,Z1025⟩,⟨(R u100 Z1860 100),Z6080,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2589 49),Z7532,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z331,Z3875,Z331,Z331⟩,⟨Z1254,Z5309,Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6544,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z7723,Z2786,Z2786⟩⟩,⟨⟨Z555,(R (R Z4359 u60 60) u124 124),Z555,Z555⟩,⟨Z1409,(R Z5536 u96 96),Z1409,Z1409⟩,⟨Z2239,Z6921,Z2239,Z2239⟩,Z2997⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3405,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z923,Z4772,Z923,Z923⟩,⟨(R Z1604 u96 96),Z5798,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u80 Z2474 80),Z7242,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u1 Z213 1),Z3675,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1057 29),Z5160,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1928,Z6249,Z1928,Z1928⟩,⟨(R Z2650 u60 60),(R Z7610 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z357,Z4046,Z357,Z357⟩,⟨Z1328,(R Z5367 u96 96),Z1328,Z1328⟩,⟨Z2166,(R (R Z6736 u24 24) u88 88),Z2166,Z2166⟩,(R u103 Z2830 103)⟩,⟨⟨(R u12 Z580 12),(R (R Z4502 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R Z5585 u60 60) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124),(R (R (R Z1462 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2299 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3046 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,Z4837,Z967,Z967⟩,⟨(R Z1735 u36 36),(R (R Z5851 u60 60) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2517 113),(R (R Z7336 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z270,Z3733,Z270,Z270⟩,⟨Z1127,(R (R Z5205 u60 60) u124 124),Z1127,Z1127⟩,⟨(R Z1972 u104 104),(R (R Z6450 u24 24) u88 88),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4179 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨Z2186,Z6807,Z2186,Z2186⟩,(R (R Z2887 u104 104) u128 128)⟩,⟨⟨Z671,(R Z4552 u96 96),Z671,Z671⟩,⟨(R u93 Z1487 93),Z5642,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R Z7014 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3204⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z991,Z5060,Z991,Z991⟩,⟨(R Z1791 u39 39),(R (R Z5907 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z294,Z3799,Z294,Z294⟩,⟨(R Z1170 u24 24),(R Z5262 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2029 103),(R (R Z6480 u24 24) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2770,(R (R Z7680 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z506 u76 76),Z4252,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1389,(R (R Z5478 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2218,(R Z6861 u104 104),Z2218,Z2218⟩,Z2956⟩,⟨⟨(R Z748 u16 16),Z4692,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2339 45),(R (R Z7095 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4722 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5738 u96 96),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2412 109),Z7225,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3635,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1035,(R (R Z5124 u60 60) u124 124),Z1035,Z1035⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z6122 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2603 113),Z7554,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3881,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1287 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2139,Z6580,Z2139,Z2139⟩,⟨Z2815,(R Z7771 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R Z560 u76 76),(R Z4379 u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1413,(R Z5541 u96 96),Z1413,Z1413⟩,⟨Z2243,(R (R Z6947 u24 24) u88 88),Z2243,Z2243⟩,Z3016⟩⟩,⟨⟨⟨Z35,Z3436,Z35,Z35⟩,⟨Z927,(R (R Z4796 u60 60) u124 124),Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5808 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z7308 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3694,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,(R (R Z6354 u24 24) u88 88),Z1937,Z1937⟩,⟨(R (R Z2654 u36 36) u60 60),(R (R Z7636 u24 24) u88 88),(R (R Z2654 u36 36) u60 60),(R (R Z2654 u36 36) u60 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4130,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1337,(R (R Z5387 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2174,Z6753,Z2174,Z2174⟩,Z2835⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4527 u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1468 29),(R Z5601 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),(R (R Z6980 u24 24) u88 88),(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R Z3050 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3491,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z4869,Z971,Z971⟩,⟨(R u100 Z1750 100),(R (R Z5857 u60 60) u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2522,(R (R Z7340 u24 24) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z281,Z3756,Z281,Z281⟩,⟨Z1139,(R Z5224 u96 96),Z1139,Z1139⟩,⟨(R Z1976 u104 104),(R (R Z6456 u24 24) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,(R (R (R Z7660 u24 24) u88 88) u104 104),Z2731,Z2731⟩⟩,⟨⟨Z455,Z4187,Z455,Z455⟩,⟨Z1358,Z5437,Z1358,Z1358⟩,⟨Z2197,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2197,Z2197⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z4610 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z7039,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z998,Z5075,Z998,Z998⟩,⟨(R u100 Z1799 100),Z6008,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2554 113),(R (R Z7505 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z3830,Z298,Z298⟩,⟨Z1186,(R Z5267 u96 96),Z1186,Z1186⟩,⟨Z2050,(R (R Z6488 u24 24) u88 88),Z2050,Z2050⟩,⟨Z2774,Z7692,Z2774,Z2774⟩⟩,⟨⟨Z510,(R Z4270 u96 96),Z510,Z510⟩,⟨Z1393,Z5493,Z1393,Z1393⟩,⟨Z2223,Z6891,Z2223,Z2223⟩,(R Z2968 u60 60)⟩,⟨⟨(R u80 Z758 80),(R (R Z4698 u60 60) u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1507 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),(R (R Z7111 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R (R Z4727 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1568 29),(R Z5742 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3644,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1039,(R (R Z5135 u60 60) u124 124),Z1039,Z1039⟩,⟨(R Z1894 u39 39),Z6192,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4007 u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1304,Z5343,Z1304,Z1304⟩,⟨Z2152,Z6680,Z2152,Z2152⟩,⟨(R u103 Z2819 103),(R Z7813 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z564,Z4418,Z564,Z564⟩,⟨(R u12 Z1419 12),(R (R Z5569 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6956,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R Z3023 u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z933,(R (R Z4810 u60 60) u124 124),Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5815 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1101,Z5182,Z1101,Z1101⟩,⟨Z1948,(R (R Z6402 u24 24) u88 88),Z1948,Z1948⟩,⟨(R u100 Z2666 100),(R (R Z7640 u24 24) u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u80 Z384 80),(R Z4147 u96 96),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1344,Z5407,Z1344,Z1344⟩,⟨Z2178,(R (R Z6767 u24 24) u88 88),Z2178,Z2178⟩,(R u64 Z2845 64)⟩,⟨⟨Z618,(R Z4540 u96 96),Z618,Z618⟩,⟨(R u29 Z1473 29),Z5618,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6987,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z981,(R (R Z4886 u60 60) u124 124),Z981,Z981⟩,⟨Z1755,(R (R Z5861 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z7345 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z286,Z3761,Z286,Z286⟩,⟨(R Z1144 u88 88),Z5241,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2020 103),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2750,(R (R (R Z7664 u24 24) u88 88) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z475 12),(R Z4211 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1368,(R Z5458 u96 96),Z1368,Z1368⟩,⟨Z2206,(R (R Z6825 u24 24) u88 88),Z2206,Z2206⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 Z711 80),Z4618,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1495 93),(R Z5656 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z7054,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1005,(R (R Z5085 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u100 Z1846 100),(R (R Z6054 u24 24) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2558 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,Z3850,Z308,Z308⟩,⟨Z1192,(R (R Z5295 u60 60) u124 124),Z1192,Z1192⟩,⟨(R (R Z2055 u36 36) u39 39),Z6512,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2778,(R Z7705 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4302 u60 60) u124 124),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1400,(R (R Z5503 u60 60) u124 124),Z1400,Z1400⟩,⟨Z2230,Z6906,Z2230,Z2230⟩,Z2982⟩,⟨⟨(R u80 Z805 80),Z4704,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1531 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R Z7150 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z4755,Z908,Z908⟩,⟨(R u93 Z1592 93),(R Z5748 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u64 Z2443 64),(R (R Z7234 u24 24) u88 88),(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨(R u100 Z186 100),Z3651,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u29 Z1044 29),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6208,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z7573 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4038 u60 60) u124 124),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1321,(R Z5352 u96 96),Z1321,Z1321⟩,⟨Z2159,Z6721,Z2159,Z2159⟩,(R u103 Z2823 103)⟩,⟨⟨(R u12 Z573 12),Z4451,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1427 12),(R (R Z5578 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u100 Z2279 100),(R (R Z6971 u24 24) u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3042⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,Z4825,Z958,Z958⟩,⟨Z1712,Z5846,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R (R Z7332 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z262,Z3719,Z262,Z262⟩,⟨(R Z1117 u24 24),(R (R Z5190 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1967,Z6432,Z1967,Z1967⟩,⟨(R Z2676 u124 124),(R (R Z7645 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4162,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,Z5413,Z1348,Z1348⟩,⟨Z2182,Z6774,Z2182,Z2182⟩,Z2852⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4547 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z5632,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6994,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3527,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z985,(R (R Z4898 u60 60) u124 124),Z985,Z985⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z5867 u60 60) u124 124),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2530 49),(R Z7371 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z290,Z3793,Z290,Z290⟩,⟨Z1148,Z5254,Z1148,Z1148⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6472 u24 24) u88 88),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2763,(R (R Z7673 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z495,(R (R Z4244 u60 60) u124 124),Z495,Z495⟩,⟨Z1381,(R Z5462 u96 96),Z1381,Z1381⟩,⟨Z2212,(R Z6831 u104 104),Z2212,Z2212⟩,(R u113 Z2934 113)⟩,⟨⟨Z724,(R (R Z4663 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1499 93),(R Z5662 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R (R Z7083 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1018,Z5097,Z1018,Z1018⟩,⟨(R u100 Z1853 100),Z6065,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2578 49),Z7522,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3861,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1197 u88 88),Z5302,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),Z6536,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,(R Z7709 u104 104),Z2782,Z2782⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨Z1405,(R Z5521 u96 96),Z1405,Z1405⟩,⟨Z2235,Z6910,Z2235,Z2235⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R Z4711 u60 60) u124 124),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u93 Z1535 93),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),(R Z7180 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u80 (R Z829 u76 76) 80) u96 96),Z4719,(R (R u80 (R Z829 u76 76) 80) u96 96),(R (R u80 (R Z829 u76 76) 80) u96 96)⟩,⟨(R u29 Z1555 29),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z7209,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u12 Z146 12),Z3620,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1029,Z5118,Z1029,Z1029⟩,⟨(R u100 Z1864 100),Z6084,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2590 49),Z7533,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z332,Z3876,Z332,Z332⟩,⟨(R u29 Z1255 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6548,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z7727,Z2787,Z2787⟩⟩,⟨⟨Z556,Z4364,Z556,Z556⟩,⟨Z1410,(R Z5537 u96 96),Z1410,Z1410⟩,⟨Z2240,Z6925,Z2240,Z2240⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z4779,Z924,Z924⟩,⟨(R u64 Z1613 64),(R (R Z5799 u60 60) u124 124),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R Z2482 u104 104) u128 128),Z7243,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z221 65),Z3689,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,Z6251,Z1931,Z1931⟩,⟨(R Z2651 u36 36),(R (R Z7633 u24 24) u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨Z360,Z4047,Z360,Z360⟩,⟨Z1330,(R Z5368 u96 96),Z1330,Z1330⟩,⟨Z2170,Z6746,Z2170,Z2170⟩,Z2831⟩,⟨⟨(R u12 Z581 12),(R (R Z4503 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5587 u96 96),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),(R (R Z6976 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z968,(R (R Z4846 u60 60) u124 124),Z968,Z968⟩,⟨(R Z1736 u36 36),(R (R Z5854 u60 60) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2518 113),(R (R Z7337 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z275,Z3735,Z275,Z275⟩,⟨Z1128,(R Z5211 u96 96),Z1128,Z1128⟩,⟨(R Z1973 u104 104),(R (R Z6451 u24 24) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4180 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5432 u96 96),Z1355,Z1355⟩,⟨Z2187,(R (R Z6818 u24 24) u88 88),Z2187,Z2187⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R Z692 u16 16),Z4594,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z7016,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,Z5064,Z992,Z992⟩,⟨(R u103 (R u100 Z1796 100) 103),(R (R Z5982 u24 24) u88 88),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2551 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z295,Z3800,Z295,Z295⟩,⟨(R Z1171 u24 24),(R Z5264 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2044,(R (R Z6482 u24 24) u88 88),Z2044,Z2044⟩,⟨Z2771,(R (R Z7683 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R Z507 u76 76),Z4254,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1390,Z5479,Z1390,Z1390⟩,⟨Z2219,Z6884,Z2219,Z2219⟩,Z2965⟩,⟨⟨(R u80 Z755 80),Z4694,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1504 29),Z5693,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2356 109),(R (R Z7107 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4723 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5739 u96 96),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7227 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z164 u36 36),Z3639,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1036 u88 88),Z5126,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z6124 u24 24) u88 88),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u113 Z2604 113),Z7562,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3889,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2148,Z6584,Z2148,Z2148⟩,⟨(R u103 Z2816 103),(R Z7773 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4410 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1414,Z5554,Z1414,Z1414⟩,⟨(R u12 Z2246 12),Z6948,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3017⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z930,Z4798,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5810,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z7310,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3696,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),Z5177,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z6356 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u100 Z2660 100),(R (R Z7637 u24 24) u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4138,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1341,(R (R Z5400 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2175,(R Z6756 u104 104),Z2175,Z2175⟩,Z2840⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4535 u96 96),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1469 29),(R Z5602 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2306 45),Z6982,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3051⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,Z4872,Z972,Z972⟩,⟨(R u100 Z1751 100),Z5858,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2523 49),(R (R Z7341 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3758,Z282,Z282⟩,⟨Z1140,Z5229,Z1140,Z1140⟩,⟨(R u103 Z2015 103),(R (R Z6458 u24 24) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2734,(R (R (R Z7661 u24 24) u88 88) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z459,Z4198,Z459,Z459⟩,⟨Z1359,(R (R Z5440 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2198,(R (R Z6822 u24 24) u88 88),Z2198,Z2198⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R u80 Z708 80),(R (R Z4611 u60 60) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),Z5648,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R (R Z7041 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z999,(R Z5077 u96 96),Z999,Z999⟩,⟨(R u100 Z1800 100),Z6032,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2555 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z299,Z3842,Z299,Z299⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨(R (R Z2051 u36 36) u39 39),Z6496,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2775,Z7698,Z2775,Z2775⟩⟩,⟨⟨(R Z511 u76 76),Z4278,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1394,(R (R Z5496 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2224,Z6899,Z2224,Z2224⟩,(R Z2970 u60 60)⟩,⟨⟨(R u80 Z760 80),(R (R Z4699 u60 60) u124 124),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1508 29),Z5701,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R (R Z7112 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,(R (R Z4728 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1569 29),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7231 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z179,Z3645,Z179,Z179⟩,⟨(R Z1040 u88 88),(R Z5141 u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6193,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2614 113),(R (R (R Z7570 u24 24) u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z4016,Z343,Z343⟩,⟨Z1307,Z5345,Z1307,Z1307⟩,⟨Z2156,Z6713,Z2156,Z2156⟩,⟨Z2820,Z7838,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z567 12),Z4422,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u12 Z1421 12),Z5572,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2269,Z6957,Z2269,Z2269⟩,Z3037⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z934,Z4811,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5840 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z7321,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z251,Z3715,Z251,Z251⟩,⟨Z1112,(R (R Z5184 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1956,(R (R Z6404 u24 24) u88 88),Z1956,Z1956⟩,⟨Z2667,(R (R Z7641 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u80 Z390 80),Z4154,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1345,(R (R Z5409 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2179,Z6768,Z2179,Z2179⟩,Z2846⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),Z5620,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6989,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨Z87,Z3505,Z87,Z87⟩,⟨Z982,Z4889,Z982,Z982⟩,⟨Z1756,Z5862,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z7346,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨(R Z1145 u88 88),(R (R Z5244 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z6466 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2754,(R (R Z7668 u24 24) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z478,Z4235,Z478,Z478⟩,⟨Z1369,(R Z5459 u96 96),Z1369,Z1369⟩,⟨Z2209,(R (R Z6826 u24 24) u88 88),Z2209,Z2209⟩,(R u113 Z2927 113)⟩,⟨⟨(R u80 Z712 80),Z4619,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1496 93),(R Z5657 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),(R (R Z7056 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,Z5087,Z1009,Z1009⟩,⟨(R u100 Z1847 100),(R (R Z6056 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2575,(R (R Z7510 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z322 u39 39),Z3854,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1193,Z5298,Z1193,Z1193⟩,⟨(R Z2056 u36 36),Z6516,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2779,(R Z7706 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u12 Z518 12),Z4310,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1401,(R (R Z5506 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2231,Z6907,Z2231,Z2231⟩,Z2989⟩,⟨⟨(R u80 Z807 80),Z4707,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),(R Z5718 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z7175,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3392,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,Z4761,Z920,Z920⟩,⟨(R u93 Z1593 93),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2452 64),Z7239,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z188 u76 76),Z3661,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u29 Z1050 29),(R Z5146 u96 96),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6216,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2626,(R (R Z7574 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨Z347,(R (R Z4040 u60 60) u124 124),Z347,Z347⟩,⟨Z1322,Z5358,Z1322,Z1322⟩,⟨Z2160,Z6722,Z2160,Z2160⟩,(R u103 Z2827 103)⟩,⟨⟨(R u12 Z574 12),(R (R Z4458 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1430 12),Z5580,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6972 u24 24) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3043⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,Z4829,Z959,Z959⟩,⟨Z1730,(R (R Z5847 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u113 Z2514 113),(R (R Z7333 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z263,Z3724,Z263,Z263⟩,⟨(R Z1118 u24 24),(R (R Z5191 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1968,Z6436,Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R (R Z7646 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z429,Z4171,Z429,Z429⟩,⟨Z1349,Z5414,Z1349,Z1349⟩,⟨Z2183,(R (R Z6794 u24 24) u88 88),Z2183,Z2183⟩,(R u64 Z2854 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4548 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z7003,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u64 Z3169 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3528,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,Z4899,Z986,Z986⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5869 u60 60) u124 124),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2531 49),(R Z7375 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z291,Z3794,Z291,Z291⟩,⟨Z1160,(R (R Z5255 u60 60) u124 124),Z1160,Z1160⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6474 u24 24) u88 88),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2764,(R (R Z7674 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z502,Z4247,Z502,Z502⟩,⟨Z1382,(R Z5463 u96 96),Z1382,Z1382⟩,⟨Z2213,Z6832,Z2213,Z2213⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z745 u16 16),Z4671,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1500,Z5675,Z1500,Z1500⟩,⟨(R u45 Z2336 45),Z7084,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1019,(R (R Z5099 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u100 Z1854 100),Z6068,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2579 49),Z7524,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨(R Z1198 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6537 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z7716,Z2783,Z2783⟩⟩,⟨⟨Z550,Z4351,Z550,Z550⟩,⟨Z1406,Z5527,Z1406,Z1406⟩,⟨Z2236,Z6911,Z2236,Z2236⟩,(R Z2994 u124 124)⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z4712 u60 60) u124 124),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5723 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z7181,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4720,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5736 u96 96),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7213,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u12 Z152 12),Z3632,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1030,Z5120,Z1030,Z1030⟩,⟨(R (R u100 Z1865 100) u104 104),Z6096,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2591 49),Z7546,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3879,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1281 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6560,Z2133,Z2133⟩,⟨Z2791,(R Z7733 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z557,Z4366,Z557,Z557⟩,⟨Z1411,(R Z5538 u96 96),Z1411,Z1411⟩,⟨Z2241,Z6926,Z2241,Z2241⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,(R (R Z4781 u60 60) u124 124),Z925,Z925⟩,⟨(R u64 Z1619 64),(R (R Z5804 u60 60) u124 124),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u49 Z2490 49),Z7245,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3690,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),Z5172,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1935,Z6256,Z1935,Z1935⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R Z7634 u24 24) u88 88),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z366,Z4123,Z366,Z366⟩,⟨Z1335,(R (R (R Z5370 u60 60) u96 96) u124 124),Z1335,Z1335⟩,⟨Z2171,Z6748,Z2171,Z2171⟩,(R u103 Z2832 103)⟩,⟨⟨(R u12 Z585 12),Z4510,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R (R Z1464 u76 76) u96 96) u124 124),Z5589,(R (R (R Z1464 u76 76) u96 96) u124 124),(R (R (R Z1464 u76 76) u96 96) u124 124)⟩,⟨(R u45 Z2302 45),(R (R Z6977 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3048 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z4855 u96 96),Z969,Z969⟩,⟨Z1737,Z5855,Z1737,Z1737⟩,⟨(R u113 Z2519 113),(R (R Z7338 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,Z3737,Z276,Z276⟩,⟨Z1131,Z5213,Z1131,Z1131⟩,⟨(R Z1974 u104 104),(R (R Z6452 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4183,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5434,Z1356,Z1356⟩,⟨Z2188,(R (R Z6819 u24 24) u88 88),Z2188,Z2188⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z693 u16 16),Z4603,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1489 93),Z5645,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z7020,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z993,Z5068,Z993,Z993⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z5984 u24 24) u88 88),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2552 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z296,Z3811,Z296,Z296⟩,⟨(R Z1172 u24 24),(R (R (R Z5265 u60 60) u96 96) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,(R (R Z6484 u24 24) u88 88),Z2045,Z2045⟩,⟨Z2772,(R (R Z7685 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z508 u76 76),Z4258,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1391,(R (R Z5491 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2220,(R (R Z6889 u24 24) u88 88),Z2220,Z2220⟩,Z2966⟩,⟨⟨(R u80 Z756 80),Z4695,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1505 29),Z5694,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2357 109),(R (R Z7108 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4724 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),(R (R Z7228 u24 24) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z173,Z3641,Z173,Z173⟩,⟨(R Z1037 u88 88),(R Z5127 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R u100 Z1870 100) u104 104),(R (R Z6186 u24 24) u88 88),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u113 Z2605 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3986,Z340,Z340⟩,⟨(R u93 Z1293 93),Z5340,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6640,Z2150,Z2150⟩,⟨Z2817,(R Z7805 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4411 u60 60) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u12 Z1416 12),(R (R Z5556 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2249 12),Z6949,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3451,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z931,Z4804,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5811 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z7311,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1091,Z5178,Z1091,Z1091⟩,⟨Z1943,Z6378,Z1943,Z1943⟩,⟨Z2661,(R (R Z7638 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z380,Z4139,Z380,Z380⟩,⟨Z1342,Z5401,Z1342,Z1342⟩,⟨Z2176,Z6757,Z2176,Z2176⟩,Z2841⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4538 u96 96),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1470 29),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6983,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,(R (R Z4873 u60 60) u124 124),Z979,Z979⟩,⟨(R u100 Z1752 100),Z5859,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2524 49),Z7343,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z284,Z3759,Z284,Z284⟩,⟨(R Z1142 u88 88),(R (R Z5232 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2016 103),(R (R Z6460 u24 24) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2748,(R (R (R Z7662 u24 24) u88 88) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z471 12),Z4207,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1360,(R (R Z5451 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2199,(R (R Z6823 u24 24) u88 88),Z2199,Z2199⟩,Z2893⟩,⟨⟨(R u80 Z709 80),(R (R Z4612 u60 60) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z7042,Z2329,Z2329⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z5079,Z1003,Z1003⟩,⟨(R u103 Z1808 103),Z6036,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2556 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨Z1190,(R (R Z5282 u60 60) u124 124),Z1190,Z1190⟩,⟨(R (R Z2052 u36 36) u39 39),(R Z6503 u104 104),(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2776,Z7702,Z2776,Z2776⟩⟩,⟨⟨Z512,Z4286,Z512,Z512⟩,⟨Z1395,(R (R Z5500 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2225,Z6903,Z2225,Z2225⟩,Z2978⟩,⟨⟨Z767,(R (R Z4700 u60 60) u124 124),Z767,Z767⟩,⟨(R u29 Z1509 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z7121,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,Z4731,Z906,Z906⟩,⟨(R u93 Z1590 93),(R Z5746 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),(R (R Z7232 u24 24) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u100 Z180 100),Z3647,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1041 u88 88),(R Z5142 u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1905 109),Z6196,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4030,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1315,Z5347,Z1315,Z1315⟩,⟨Z2157,Z6714,Z2157,Z2157⟩,(R u103 Z2821 103)⟩,⟨⟨(R u12 Z568 12),(R Z4426 u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1424,(R (R Z5574 u60 60) u124 124),Z1424,Z1424⟩,⟨(R u100 Z2270 100),(R (R Z6959 u24 24) u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3038⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,Z4812,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z7322,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z3716,Z255,Z255⟩,⟨Z1114,Z5186,Z1114,Z1114⟩,⟨Z1957,(R Z6418 u104 104),Z1957,Z1957⟩,⟨(R u100 Z2670 100),(R (R Z7643 u24 24) u88 88),(R u100 Z2670 100),(R u100 Z2670 100)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4155,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1346,Z5411,Z1346,Z1346⟩,⟨Z2180,(R Z6771 u104 104),Z2180,Z2180⟩,(R u64 Z2848 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2316 109),Z6992,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨Z983,(R (R Z4891 u60 60) u124 124),Z983,Z983⟩,⟨Z1763,(R (R Z5863 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2528 49),Z7348,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z288,Z3767,Z288,Z288⟩,⟨Z1146,(R Z5247 u96 96),Z1146,Z1146⟩,⟨(R u103 Z2022 103),(R (R Z6468 u24 24) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2757,(R (R Z7670 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨Z491,(R (R Z4242 u60 60) u124 124),Z491,Z491⟩,⟨Z1374,(R Z5460 u96 96),Z1374,Z1374⟩,⟨Z2210,(R (R Z6827 u24 24) u88 88),Z2210,Z2210⟩,(R u113 Z2928 113)⟩,⟨⟨Z715,Z4658,Z715,Z715⟩,⟨(R u93 Z1497 93),(R Z5658 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z7057,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1014 u24 24),Z5093,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u100 Z1848 100),Z6060,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2576 49),Z7512,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3855,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1195 u88 88),Z5299,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,⟨Z2780,(R Z7707 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z519 12),(R Z4326 u96 96),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1403,(R (R Z5507 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2232,Z6908,Z2232,Z2232⟩,Z2990⟩,⟨⟨(R u80 Z812 80),Z4708,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1533 93),(R Z5719 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),(R (R Z7176 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3393,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,(R (R Z4765 u60 60) u124 124),Z921,Z921⟩,⟨(R u93 Z1594 93),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2457 u16 16),(R Z7240 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z194,Z3665,Z194,Z194⟩,⟨(R u29 Z1051 29),(R Z5147 u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,(R (R Z6246 u24 24) u88 88),Z1924,Z1924⟩,⟨Z2628,(R (R Z7575 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z353,Z4043,Z353,Z353⟩,⟨Z1323,(R (R Z5360 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2162,Z6729,Z2162,Z2162⟩,Z2828⟩,⟨⟨(R u12 Z575 12),(R Z4470 u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1441,(R (R Z5581 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u45 Z2297 45),(R (R Z6973 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3044⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z960,Z4831,Z960,Z960⟩,⟨(R Z1733 u36 36),Z5849,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2515 113),(R (R Z7334 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3726,Z267,Z267⟩,⟨(R Z1119 u24 24),Z5192,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,Z6440,Z1969,Z1969⟩,⟨(R u49 Z2700 49),(R (R Z7647 u24 24) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4175,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R (R Z5415 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2184,Z6795,Z2184,Z2184⟩,(R u64 Z2857 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4550 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z5636,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z7009 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3183⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3531,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z988,(R (R Z4901 u60 60) u124 124),Z988,Z988⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5870 u60 60) u124 124),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2532 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3795,Z292,Z292⟩,⟨Z1167,(R Z5259 u96 96),Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6476 u24 24) u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2768,(R (R Z7678 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z503,Z4250,Z503,Z503⟩,⟨Z1383,Z5474,Z1383,Z1383⟩,⟨Z2214,Z6834,Z2214,Z2214⟩,Z2942⟩,⟨⟨(R Z746 u16 16),(R (R Z4682 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5677 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z7085,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨(R u100 Z1858 100),Z6073,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2587 49),Z7525,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨(R Z1199 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6538 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z7718,Z2784,Z2784⟩⟩,⟨⟨Z551,Z4356,Z551,Z551⟩,⟨Z1407,Z5531,Z1407,Z1407⟩,⟨Z2237,Z6918,Z2237,Z2237⟩,(R Z2995 u124 124)⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4715,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R Z1552 u96 96),(R Z5732 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2394 45),Z7183,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32967 ok32967)
